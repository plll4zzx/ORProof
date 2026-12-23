"""A backend returns evidence, not a domain verdict. Exercise both module dispatch paths."""
import ast
import subprocess
from unittest import TestCase
from unittest.mock import Mock, patch

from checks import freeze
from core.math import Diagnostic, load
from formal import branch_cache, capacity, f0, kernel, repair
from formal.isolated import Denied, LeanHost
from formal.revision import verifier
from frontends.task import compile_task, execute
from library import performance
from library.capacity import Capacity
from library.flow import Arc, Network
from library.flow_priority import assess
from tests.test_revision import example


ROOT = kernel.ROOT.parent


def simulated(names, fault):
    names = tuple(names)
    if fault == "malformed":
        return None
    if fault == "missing":
        names = names[1:]
    axioms = {n: [] for n in names}
    if fault == "forbidden":
        axioms[names[0]] = ["sorryAx"]
    log = "".join(f"ORPROOF_AXIOMS {n} {','.join(deps)}\n" for n, deps in axioms.items())
    if fault == "disagreement":
        axioms[names[-1]] = ["propext"]
    if fault == "duplicate":
        log += log
    if fault == "no_transcript":
        log = ""
    return ("proved" if fault == "domain_status" else "accepted", axioms, "ORPROOF_RUN sample\n"+log)


FAULTS = ("missing", "forbidden", "disagreement", "duplicate", "no_transcript", "domain_status", "malformed")


# File and enclosing function both matter. Another caller must never be
# able to replace a missing one merely by preserving the aggregate count.
ORIGINAL_CALLERS = """
formal/allocation.py:verify formal/analysis.py:verify_floor formal/backend.py:verify
formal/box_trace.py:check formal/branch_bound.py:certify formal/capacity.py:verify
formal/cutpoints.py:verify formal/delivery.py:certify formal/dispatch.py:certify
formal/f0.py:verify formal/face.py:certify formal/face_link.py:certify
formal/fixed_map.py:certify formal/frontier.py:audit formal/gap.py:_certify
formal/instances.py:application formal/loops.py:_check formal/mps.py:certify
formal/obligations.py:_batch formal/projection.py:verify formal/queue_proof.py:certify
formal/refinement.py:_artifact formal/refinement.py:_sample formal/relaxation.py:_audit
formal/reversal.py:verify formal/revision.py:verify formal/semantics.py:certify
formal/separation.py:prove formal/strict_bound.py:certify formal/structures.py:check_rule
formal/symbolic_map.py:certify formal/transform.py:verify library/knapsack.py:verify_table
library/pack_trace.py:check library/performance.py:_link library/table_program.py:check_translation
library/table_program.py:_check_source
""".split()


# Keep the original 37 sites and two later M1 sites independently checked.
# Record the M2 arguments as well as the owner, including both compile hooks.
M2_CALLS = {
    "frontends/exact_comparison.py:prove": ["kernel.ROOT, code, names"],
    "frontends/family_cost.py:prove": ["kernel.ROOT, code, names"],
    "frontends/polynomial.py:certify": ["BRIDGE, source, names"],
    "formal/bellman.py:certify": ["kernel.ROOT, code, names"],
    "formal/decomposition.py:certify": ["kernel.ROOT, code, names"],
    "formal/family_goal.py:preview": ["kernel.ROOT, source, [ns + '.aligned']"],
    "formal/family_graph.py:graph": ["kernel.ROOT, source, profile['declarations']"],
    "formal/family_parts.py:audit": ["kernel.ROOT, code, names",
                                     "kernel.ROOT, text, decls, backend=partial(self._compile, key)"],
    "formal/family_reuse.py:check": ["kernel.ROOT, source, tail, backend=self._revision"],
    "formal/histories.py:certify": ["kernel.ROOT, code, names"],
    "formal/path_execution.py:certify": ["kernel.ROOT, code, names"],
    "formal/stack_machine.py:certify": ["kernel.ROOT, source, names"],
    "formal/stack_paths.py:certify": ["kernel.ROOT, source, names"],
    "formal/timing.py:certify": ["kernel.ROOT, code, names"],
}


class ModuleGate(TestCase):
    def test_adapter_inventory_has_no_unchecked_runner_calls(self):
        # Also reject rebinding the raw checker to a local alias. Only the
        # central gate may invoke it. Isolated and branch builds consume raw logs.
        sites, callers, m2, m3 = {}, [], [], []
        for folder in ("core", "frontends", "formal", "library"):
            for _, path in freeze._walk(ROOT, ROOT/folder):
                if path.suffix != ".py" or path == kernel.ROOT/"kernel.py":
                    continue
                tree = ast.parse(path.read_bytes(), filename=str(path))
                parents = {child: node for node in ast.walk(tree) for child in ast.iter_child_nodes(node)}
                for node in ast.walk(tree):
                    if isinstance(node, ast.alias) and node.name == "check_module":
                        self.assertIsNone(node.asname, path)
                    if not isinstance(node, (ast.Attribute, ast.Name)):
                        continue
                    name = node.id if isinstance(node, ast.Name) else node.attr
                    if name == "check_module":
                        keyword = parents[node]
                        self.assertIsInstance(keyword, ast.keyword, path)
                        self.assertEqual(keyword.arg, "backend", path)
                        self.assertEqual(ast.unparse(parents[keyword].func), "audited_module", path)
                    if name == "audited_module":
                        self.assertIsInstance(parents[node], ast.Call, path)
                        key = path.relative_to(ROOT).as_posix()
                        owner = parents[node]
                        self.assertIs(owner.func, node)
                        while owner in parents and not isinstance(owner, ast.FunctionDef):
                            owner = parents[owner]
                        self.assertIsInstance(owner, ast.FunctionDef, path)
                        location = key+":"+owner.name
                        if location in M2_CALLS:
                            m2.append((location, ast.dump(parents[node])))
                            continue
                        if location == "frontends/research_transfer.py:propose":
                            m3.append(ast.dump(parents[node]))
                            continue
                        callers.append(location)
                        sites[key] = sites.get(key, 0)+1
        expected = [(location, ast.dump(ast.parse("kernel.audited_module("+args+")", mode="eval").body))
                    for location, signatures in M2_CALLS.items() for args in signatures]
        proposal = ast.parse("kernel.audited_module(kernel.ROOT, source, [NAME])", mode="eval")
        self.assertEqual(m3, [ast.dump(proposal.body)])
        self.assertEqual(len(expected), 15)
        self.assertCountEqual(m2, expected)
        self.assertCountEqual(callers, [*ORIGINAL_CALLERS, "formal/repair.py:check", "formal/keyed.py:certify"])
        self.assertEqual(sites.pop("formal/keyed.py"), 1)
        self.assertEqual(sites.pop("formal/repair.py"), 1)
        self.assertEqual(sum(sites.values()), 37, sites)
        self.assertEqual(len(sites), 35, sites)
        self.assertEqual(sites["formal/refinement.py"], 2)
        self.assertEqual(sites["library/table_program.py"], 2)

    def test_exact_names_and_trusted_status_vocabulary(self):
        names = ["alpha", "beta"]
        for fault in FAULTS:
            with self.subTest(fault=fault):
                runner = Mock(return_value=simulated(names, fault))
                result = kernel.audited_module(kernel.ROOT, "source", iter(names), backend=runner)
                runner.assert_called_once_with(kernel.ROOT, "source", tuple(names))
                self.assertEqual(result, ("unknown", {}, "invalid_evidence"))
        runner = Mock(side_effect=AssertionError("invalid request reached Lean"))
        for invalid in ([], "alpha", ["alpha", "alpha"], ["bad name"]):
            self.assertEqual(kernel.audited_module(kernel.ROOT, "", invalid, backend=runner)[0],
                             "incomplete_audit")
        for state in ("open", "forbidden_axiom", "incomplete_audit", "lean_error"):
            failed = (state, {}, "not a success")
            with patch.object(kernel, "check_module", return_value=failed):
                self.assertEqual(kernel.audited_module(kernel.ROOT, "", names), failed)

    def test_exit_status_and_transport_failure(self):
        log = "ORPROOF_AXIOMS theoremOne \n"
        for code, text, expected in [(0, log, "accepted"), (False, log, "lean_error"),
                                     (1, log, "lean_error"), (None, log, "lean_error"),
                                     (0, None, "lean_error"), (0, log+log, "incomplete_audit")]:
            response = subprocess.CompletedProcess([], code, stdout=text)
            token = kernel.transport.set(lambda command, source: response)
            try:
                result = kernel.audited_module(kernel.ROOT, "source", ["theoremOne"])
                self.assertEqual(result[0], expected)
            finally:
                kernel.transport.reset(token)
        with patch.object(kernel, "check_module", side_effect=subprocess.TimeoutExpired("lean", 1)):
            with self.assertRaises(subprocess.TimeoutExpired):
                kernel.audited_module(kernel.ROOT, "", ["theoremOne"])

    def test_unreadable_output_on_direct_audit_paths(self):
        kernel.build(kernel.ROOT)
        host = LeanHost(".", ".", ".", 0)
        host.built.add("ORProof")
        for output in (None, b"ORPROOF_AXIOMS probe \n", ["ORPROOF_AXIOMS probe "]):
            with self.subTest(output=output):
                self.assertEqual(kernel.audit_result(0, output, ["probe"]), ("lean_error", {}))
                with patch.object(host, "invoke", return_value=(0, output)):
                    with self.assertRaisesRegex(Denied, "kernel"):
                        host.handle(["check", "probe"], "source")
                with patch.object(kernel, "lake", return_value=subprocess.CompletedProcess([], 0, output)):
                    with self.assertRaisesRegex(Diagnostic, "lean_error"):
                        branch_cache._compile("Probe", "source", {}, {"probe": "probe"})

    def test_invalid_backend_cannot_close_domain_results(self):
        selection = Capacity.read(load(ROOT/"examples/warehouse.json")).select(["West"])
        proof = dict(program_theorem="proved", toolchain="test", target_source="",
                     graph=dict(nodes=[dict(name="upper")]))
        floor = dict(status="kernel_lower_checked", kernel=dict(toolchain="test"), certificate={})
        for fault in FAULTS:
            def backend(root, source, names):
                return simulated(names, fault)

            with self.subTest(fault=fault), patch.object(capacity, "build", return_value="test"), \
                    patch.object(capacity, "check_module", side_effect=backend), \
                    patch.object(f0, "check_module", side_effect=backend), \
                    patch.object(performance, "bridge", return_value=("", ["link"])), \
                    patch.object(performance, "check_module", side_effect=backend):
                bound = capacity.verify(selection)
                self.assertIsNone(bound["reserve_lower"])
                for row in (bound, f0.verify(f0.ROOT, ""), performance._link(None, None, proof, floor, {})):
                    self.assertEqual(row["status"], "unknown")
                    self.assertEqual(row["axioms"], {})

    def test_repair_requires_a_complete_audit_for_both_certificates(self):
        for cap, theorem in ((0, "noPlan"), (1, "minimumPlan")):
            network = Network((1, -1), (Arc(0, 1, 0, cap, 1),))
            report = assess(network, [1])
            for fault in FAULTS:
                def backend(root, source, names):
                    self.assertIn(theorem, names)
                    self.assertTrue(set(repair.RULES) <= set(names))
                    return simulated(names, fault)

                with self.subTest(theorem=theorem, fault=fault), \
                     patch.object(kernel, "check_module", side_effect=backend) as runner, \
                     self.assertRaisesRegex(Diagnostic, "E_PROOF"):
                    repair.check(network, [1], report)
                runner.assert_called_once()

    def test_failed_followup_cannot_seed_instance_cache(self):
        manifest = example("schedule")
        current = compile_task(ROOT, manifest)
        execution = execute(ROOT, manifest, [])["execution"]
        verify = verifier()
        original = kernel.check_module
        calls = []

        def injected(root, source, names):
            if "sourceExit" in names:
                calls.append(tuple(names))
                return original(root, source, names)
            return simulated(names, "forbidden")

        with patch.object(kernel, "check_module", side_effect=injected):
            with self.assertRaisesRegex(Diagnostic, "invalid_evidence"):
                verify(current, execution)
        self.assertEqual(len(calls), 1)
        with patch.object(kernel, "check_module", wraps=original) as run:
            fresh = verify(current, execution)
            self.assertEqual(fresh["status"], "proved")
            self.assertEqual(sum("sourceExit" in args[2] for args, _ in run.call_args_list), 1)
            count = run.call_count
            self.assertEqual(verify(current, execution), fresh)
            self.assertEqual(run.call_count, count)

    def test_kernel_positive_and_open_remain_distinct(self):
        kernel.build(kernel.ROOT)
        for body, status in [("True.intro", "accepted"), ("False.elim True.intro", "open")]:
            source = "import ORProof.Audit\ntheorem probe : True := "+body+"\nrun_cmd ORProof.audit `probe\n"
            actual, axioms, log = kernel.audited_module(kernel.ROOT, source, ["probe"])
            self.assertEqual(actual, status, log[-400:])
            if actual == "accepted":
                self.assertEqual(axioms, {"probe": []})
