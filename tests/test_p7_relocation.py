"""The documentation move must preserve criteria, original source pins and rejection paths."""
from copy import deepcopy
import json
from unittest import TestCase
from unittest.mock import patch

from checks import freeze, trace
from tests.p7 import relocation as moved
from tests.p7.evidence import Mismatch
from tests.p7.unweighted import PIN, ROOT


class DocumentationMigration(TestCase):
    def test_cost_frontend_migration(self):
        lock = json.loads((ROOT/freeze.LOCK).read_bytes())
        old = json.loads((ROOT/"tests/p7/p7-u789.lock.json").read_bytes())
        self.assertEqual(old["id"],moved.U789_PIN)
        self.assertEqual(freeze._stamp(old["files"]),moved.U789_PIN)
        self.assertEqual(old["files"],moved.u789_inventory(lock["files"]))
        self.assertEqual(set(moved.COST_FRONTEND),
                         {"orproof/"+n+".py" for n in ("binary","driver","family","cost","integer")}
                         | {"library/p7/BinaryRows.lean"})
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.U789_PIN)
        for file in moved.COST_FRONTEND:
            with self.assertRaises(Mismatch):
                moved.u789_inventory(dict(lock["files"],**{file:"0"*64}))

    def test_family_frontend_migration(self):
        lock = json.loads((ROOT/freeze.LOCK).read_bytes())
        old = json.loads((ROOT/"tests/p7/p7-u456.lock.json").read_bytes())
        self.assertEqual(old["id"],moved.U456_PIN)
        self.assertEqual(freeze._stamp(old["files"]),moved.U456_PIN)
        self.assertEqual(old["files"],moved.u456_inventory(lock["files"]))
        self.assertEqual(set(moved.FAMILY_FRONTEND),
                         {"orproof/"+n+".py" for n in ("language","driver","family","feedback")})
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.U456_PIN)
        for file in moved.FAMILY_FRONTEND:
            with self.assertRaises(Mismatch):
                moved.u456_inventory(dict(lock["files"],**{file:"0"*64}))

    def test_integer_frontend_only(self):
        lock = json.loads((ROOT/freeze.LOCK).read_bytes())
        old = json.loads((ROOT/"tests/p7/p7-u123.lock.json").read_bytes())
        self.assertEqual(lock["id"],PIN)
        self.assertEqual(old["id"],moved.U123_PIN)
        self.assertEqual(freeze._stamp(old["files"]),moved.U123_PIN)
        self.assertEqual(old["files"],moved.u123_inventory(lock["files"]))
        self.assertEqual(set(moved.INTEGER_FRONTEND),
                         {"orproof/"+n+".py" for n in ("__main__","driver","solver","integer","transfer")})
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.U123_PIN)
        for file in moved.INTEGER_FRONTEND:
            with self.assertRaises(Mismatch):
                moved.u123_inventory(dict(lock["files"],**{file:"0"*64}))

    def test_public_entry_additions_leave_all_old_sources_intact(self):
        lock = json.loads((ROOT/freeze.LOCK).read_bytes())
        old = json.loads((ROOT/"tests/p7/p7-m415.lock.json").read_bytes())
        self.assertEqual(lock["id"],PIN)
        self.assertEqual(old["id"],moved.M415_PIN)
        self.assertEqual(freeze._stamp(old["files"]),moved.M415_PIN)
        self.assertEqual(old["files"],moved.m415_inventory(lock["files"]))
        self.assertEqual(set(moved.u123_inventory(lock["files"]))-set(old["files"]),set(moved.PUBLIC_ENTRY))
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.M415_PIN)
        for file in moved.PUBLIC_ENTRY:
            with self.assertRaises(Mismatch):
                moved.m415_inventory(dict(lock["files"],**{file:"0"*64}))

    def test_principles_migration_changes_only_handoff(self):
        current = json.loads((ROOT/freeze.LOCK).read_bytes())
        saved = json.loads((ROOT/"tests/p7/p7-m414.lock.json").read_bytes())
        public = moved.u123_inventory(current["files"])
        previous = moved.m414_inventory(current["files"])
        self.assertEqual(freeze._stamp(previous),moved.M414_PIN)
        self.assertEqual(saved,dict(current,id=moved.M414_PIN,files=previous))
        self.assertEqual([k for k in previous if previous[k]!=public[k]],["AGENTS.md"])
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.M414_PIN)
        with self.assertRaises(Mismatch):
            moved.m414_inventory(previous)

    def test_domain_migration_requires_exact_handoff_sources(self):
        lock = json.loads((ROOT / freeze.LOCK).read_bytes())
        host = moved.m3_host_inventory(lock["files"])
        self.assertEqual(freeze._stamp(host), moved.M3_HOST_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-m3-host.lock.json").read_bytes()),
                         dict(lock, files=host, id=moved.M3_HOST_PIN))
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.M3_HOST_PIN)
        with self.assertRaises(Mismatch):
            moved.m3_host_inventory(host)
        transfer = moved.m3_transfer_inventory(lock["files"])
        self.assertEqual(freeze._stamp(transfer), moved.M3_TRANSFER_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-m3-transfer.lock.json").read_bytes()),
                         dict(lock, files=transfer, id=moved.M3_TRANSFER_PIN))
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.M3_TRANSFER_PIN)
        session = moved.m3_cover_inventory(lock["files"])
        self.assertEqual(freeze._stamp(session), moved.M3_COVER_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-m3-cover.lock.json").read_bytes()),
                         dict(lock, files=session, id=moved.M3_COVER_PIN))
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.M3_COVER_PIN)
        series = moved.series_inventory(lock["files"])
        self.assertEqual(freeze._stamp(series), moved.SERIES_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-series.lock.json").read_bytes()),
                         dict(lock, files=series, id=moved.SERIES_PIN))
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.SERIES_PIN)
        launch = moved.launch_inventory(lock["files"])
        self.assertEqual(freeze._stamp(launch), moved.LAUNCH_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-launch.lock.json").read_bytes()),
                         dict(lock, files=launch, id=moved.LAUNCH_PIN))
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.LAUNCH_PIN)
        compose = moved.compose_inventory(lock["files"])
        self.assertEqual(freeze._stamp(compose), moved.COMPOSE_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-compose.lock.json").read_bytes()),
                         dict(lock, files=compose, id=moved.COMPOSE_PIN))
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.COMPOSE_PIN)
        preview = moved.preview_inventory(lock["files"])
        self.assertEqual(freeze._stamp(preview), moved.PREVIEW_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-preview.lock.json").read_bytes()),
                         dict(lock, files=preview, id=moved.PREVIEW_PIN))
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.PREVIEW_PIN)
        hamming = moved.hamming_inventory(lock["files"])
        self.assertEqual(freeze._stamp(hamming), moved.HAMMING_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-hamming.lock.json").read_bytes()),
                         dict(lock, files=hamming, id=moved.HAMMING_PIN))
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.HAMMING_PIN)
        queue_exec = moved.queue_exec_inventory(lock["files"])
        self.assertEqual(freeze._stamp(queue_exec), moved.QUEUE_EXEC_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-queue-exec.lock.json").read_bytes()),
                         dict(lock, files=queue_exec, id=moved.QUEUE_EXEC_PIN))
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.QUEUE_EXEC_PIN)
        replacement = moved.replacement_inventory(lock["files"])
        self.assertEqual(freeze._stamp(replacement), moved.REPLACEMENT_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-replacement.lock.json").read_bytes()),
                         dict(lock, files=replacement, id=moved.REPLACEMENT_PIN))
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.REPLACEMENT_PIN)
        queue_source = moved.queue_source_inventory(lock["files"])
        self.assertEqual(freeze._stamp(queue_source), moved.QUEUE_SOURCE_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-queue-source.lock.json").read_bytes()),
                         dict(lock, files=queue_source, id=moved.QUEUE_SOURCE_PIN))
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.QUEUE_SOURCE_PIN)
        replay_tests = moved.replay_tests_inventory(lock["files"])
        self.assertEqual(freeze._stamp(replay_tests), moved.REPLAY_TESTS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-replay-tests.lock.json").read_bytes()),
                         dict(lock, files=replay_tests, id=moved.REPLAY_TESTS_PIN))
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.REPLAY_TESTS_PIN)
        array_facts = moved.array_facts_inventory(lock["files"])
        self.assertEqual(freeze._stamp(array_facts), moved.ARRAY_FACTS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-array-facts.lock.json").read_bytes()),
                         dict(lock, files=array_facts, id=moved.ARRAY_FACTS_PIN))
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.ARRAY_FACTS_PIN)
        local_ranges = moved.local_ranges_inventory(lock["files"])
        self.assertEqual(freeze._stamp(local_ranges), moved.LOCAL_RANGES_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-local-ranges.lock.json").read_bytes()),
                         dict(lock, files=local_ranges, id=moved.LOCAL_RANGES_PIN))
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.LOCAL_RANGES_PIN)
        family_reuse = moved.family_reuse_inventory(lock["files"])
        self.assertEqual(freeze._stamp(family_reuse), moved.FAMILY_REUSE_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-family-reuse.lock.json").read_bytes()),
                         dict(lock, files=family_reuse, id=moved.FAMILY_REUSE_PIN))
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.FAMILY_REUSE_PIN)
        indirect_goals = moved.indirect_goals_inventory(lock["files"])
        self.assertEqual(freeze._stamp(indirect_goals), moved.INDIRECT_GOALS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-indirect-goals.lock.json").read_bytes()),
                         dict(lock, files=indirect_goals, id=moved.INDIRECT_GOALS_PIN))
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.INDIRECT_GOALS_PIN)
        branch_goals = moved.branch_goals_inventory(lock["files"])
        self.assertEqual(freeze._stamp(branch_goals), moved.BRANCH_GOALS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-branch-goals.lock.json").read_bytes()),
                         dict(lock, files=branch_goals, id=moved.BRANCH_GOALS_PIN))
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.BRANCH_GOALS_PIN)
        stack_aggregates = moved.stack_aggregates_inventory(lock["files"])
        self.assertEqual(freeze._stamp(stack_aggregates), moved.STACK_AGGREGATES_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-stack-aggregates.lock.json").read_bytes()),
                         dict(lock, files=stack_aggregates, id=moved.STACK_AGGREGATES_PIN))
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.STACK_AGGREGATES_PIN)
        ratio_goals = moved.ratio_goals_inventory(lock["files"])
        self.assertEqual(freeze._stamp(ratio_goals), moved.RATIO_GOALS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-ratio-goals.lock.json").read_bytes()),
                         dict(lock, files=ratio_goals, id=moved.RATIO_GOALS_PIN))
        with self.assertRaises(ValueError):
            freeze.verify(expect=moved.RATIO_GOALS_PIN)
        source_goals = moved.source_goals_inventory(lock["files"])
        self.assertEqual(freeze._stamp(source_goals), moved.SOURCE_GOALS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-source-goals.lock.json").read_bytes()),
                         dict(lock, files=source_goals, id=moved.SOURCE_GOALS_PIN))
        family_graph = moved.family_graph_inventory(lock["files"])
        self.assertEqual(freeze._stamp(family_graph), moved.FAMILY_GRAPH_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-family-graph.lock.json").read_bytes()),
                         dict(lock, files=family_graph, id=moved.FAMILY_GRAPH_PIN))
        m2_ledger = moved.m2_ledger_inventory(lock["files"])
        self.assertEqual(freeze._stamp(m2_ledger), moved.M2_LEDGER_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-m2-ledger.lock.json").read_bytes()),
                         dict(lock, files=m2_ledger, id=moved.M2_LEDGER_PIN))
        neighborhood_revisions = moved.neighborhood_revisions_inventory(lock["files"])
        self.assertEqual(freeze._stamp(neighborhood_revisions), moved.NEIGHBORHOOD_REVISIONS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-neighborhood-revisions.lock.json").read_bytes()),
                         dict(lock, files=neighborhood_revisions, id=moved.NEIGHBORHOOD_REVISIONS_PIN))
        table_work = moved.table_work_inventory(lock["files"])
        self.assertEqual(freeze._stamp(table_work), moved.TABLE_WORK_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-table-work.lock.json").read_bytes()),
                         dict(lock, files=table_work, id=moved.TABLE_WORK_PIN))
        exact_comparison = moved.exact_comparison_inventory(lock["files"])
        self.assertEqual(freeze._stamp(exact_comparison), moved.EXACT_COMPARISON_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-exact-comparison.lock.json").read_bytes()),
                         dict(lock, files=exact_comparison, id=moved.EXACT_COMPARISON_PIN))
        family_revisions = moved.family_revisions_inventory(lock["files"])
        self.assertEqual(freeze._stamp(family_revisions), moved.FAMILY_REVISIONS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-family-revisions.lock.json").read_bytes()),
                         dict(lock, files=family_revisions, id=moved.FAMILY_REVISIONS_PIN))
        stack_refinement = moved.stack_refinement_inventory(lock["files"])
        self.assertEqual(freeze._stamp(stack_refinement), moved.STACK_REFINEMENT_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-stack-refinement.lock.json").read_bytes()),
                         dict(lock, files=stack_refinement, id=moved.STACK_REFINEMENT_PIN))
        prefix_comparison = moved.prefix_comparison_inventory(lock["files"])
        self.assertEqual(freeze._stamp(prefix_comparison), moved.PREFIX_COMPARISON_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-prefix-comparison.lock.json").read_bytes()),
                         dict(lock, files=prefix_comparison, id=moved.PREFIX_COMPARISON_PIN))
        vector_fold = moved.vector_fold_inventory(lock["files"])
        self.assertEqual(freeze._stamp(vector_fold), moved.VECTOR_FOLD_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-vector-fold.lock.json").read_bytes()),
                         dict(lock, files=vector_fold, id=moved.VECTOR_FOLD_PIN))
        family_cost = moved.family_cost_inventory(lock["files"])
        self.assertEqual(freeze._stamp(family_cost), moved.FAMILY_COST_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-family-cost.lock.json").read_bytes()),
                         dict(lock, files=family_cost, id=moved.FAMILY_COST_PIN))
        stack_paths = moved.stack_paths_inventory(lock["files"])
        self.assertEqual(freeze._stamp(stack_paths), moved.STACK_PATHS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-stack-paths.lock.json").read_bytes()),
                         dict(lock, files=stack_paths, id=moved.STACK_PATHS_PIN))
        stack_execution = moved.stack_execution_inventory(lock["files"])
        self.assertEqual(freeze._stamp(stack_execution), moved.STACK_EXECUTION_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-stack-execution.lock.json").read_bytes()),
                         dict(lock, files=stack_execution, id=moved.STACK_EXECUTION_PIN))
        path_execution = moved.path_execution_inventory(lock["files"])
        self.assertEqual(freeze._stamp(path_execution), moved.PATH_EXECUTION_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-path-execution.lock.json").read_bytes()),
                         dict(lock, files=path_execution, id=moved.PATH_EXECUTION_PIN))
        observation_timing = moved.observation_timing_inventory(lock["files"])
        self.assertEqual(freeze._stamp(observation_timing), moved.OBSERVATION_TIMING_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-observation-timing.lock.json").read_bytes()),
                         dict(lock, files=observation_timing, id=moved.OBSERVATION_TIMING_PIN))
        benders = moved.benders_inventory(lock["files"])
        self.assertEqual(freeze._stamp(benders), moved.BENDERS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-benders.lock.json").read_bytes()),
                         dict(lock, files=benders, id=moved.BENDERS_PIN))
        bellman = moved.bellman_inventory(lock["files"])
        self.assertEqual(freeze._stamp(bellman), moved.BELLMAN_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-bellman.lock.json").read_bytes()),
                         dict(lock, files=bellman, id=moved.BELLMAN_PIN))
        history_policies = moved.history_policies_inventory(lock["files"])
        self.assertEqual(freeze._stamp(history_policies), moved.HISTORY_POLICIES_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-history-policies.lock.json").read_bytes()),
                         dict(lock, files=history_policies, id=moved.HISTORY_POLICIES_PIN))
        real_bounds = moved.real_bounds_inventory(lock["files"])
        self.assertEqual(freeze._stamp(real_bounds), moved.REAL_BOUNDS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-real-bounds.lock.json").read_bytes()),
                         dict(lock, files=real_bounds, id=moved.REAL_BOUNDS_PIN))
        descent = moved.descent_inventory(lock["files"])
        self.assertEqual(freeze._stamp(descent), moved.DESCENT_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-descent.lock.json").read_bytes()),
                         dict(lock, files=descent, id=moved.DESCENT_PIN))
        queue_work = moved.queue_work_inventory(lock["files"])
        self.assertEqual(freeze._stamp(queue_work), moved.QUEUE_WORK_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-queue-work.lock.json").read_bytes()),
                         dict(lock, files=queue_work, id=moved.QUEUE_WORK_PIN))
        retention_backup = moved.retention_backup_inventory(lock["files"])
        self.assertEqual(freeze._stamp(retention_backup), moved.RETENTION_BACKUP_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-retention-backup.lock.json").read_bytes()),
                         dict(lock, files=retention_backup, id=moved.RETENTION_BACKUP_PIN))
        retention_delivery = moved.retention_delivery_inventory(lock["files"])
        self.assertEqual(freeze._stamp(retention_delivery), moved.RETENTION_DELIVERY_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-retention-delivery.lock.json").read_bytes()),
                         dict(lock, files=retention_delivery, id=moved.RETENTION_DELIVERY_PIN))
        retention_review = moved.retention_review_inventory(lock["files"])
        self.assertEqual(freeze._stamp(retention_review), moved.RETENTION_REVIEW_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-retention-review.lock.json").read_bytes()),
                         dict(lock, files=retention_review, id=moved.RETENTION_REVIEW_PIN))
        grant_lock = moved.grant_lock_inventory(lock["files"])
        self.assertEqual(freeze._stamp(grant_lock), moved.GRANT_LOCK_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-grant-lock.lock.json").read_bytes()),
                         dict(lock, files=grant_lock, id=moved.GRANT_LOCK_PIN))
        expiry = moved.expiry_inventory(lock["files"])
        self.assertEqual(freeze._stamp(expiry), moved.EXPIRY_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-expiry.lock.json").read_bytes()),
                         dict(lock, files=expiry, id=moved.EXPIRY_PIN))
        close_nine = moved.close_nine_inventory(lock["files"])
        self.assertEqual(freeze._stamp(close_nine), moved.CLOSE_NINE_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-close-nine.lock.json").read_bytes()),
                         dict(lock, files=close_nine, id=moved.CLOSE_NINE_PIN))
        retention = moved.retention_inventory(lock["files"])
        self.assertEqual(freeze._stamp(retention), moved.RETENTION_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-retention.lock.json").read_bytes()),
                         dict(lock, files=retention, id=moved.RETENTION_PIN))
        close_eight = moved.close_eight_inventory(lock["files"])
        self.assertEqual(freeze._stamp(close_eight), moved.CLOSE_EIGHT_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-close-eight.lock.json").read_bytes()),
                         dict(lock, files=close_eight, id=moved.CLOSE_EIGHT_PIN))
        close_seven = moved.close_seven_inventory(lock["files"])
        self.assertEqual(freeze._stamp(close_seven), moved.CLOSE_SEVEN_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-close-seven.lock.json").read_bytes()),
                         dict(lock, files=close_seven, id=moved.CLOSE_SEVEN_PIN))
        close_six = moved.close_six_inventory(lock["files"])
        self.assertEqual(freeze._stamp(close_six), moved.CLOSE_SIX_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-close-six.lock.json").read_bytes()),
                         dict(lock, files=close_six, id=moved.CLOSE_SIX_PIN))
        close_five = moved.close_five_inventory(lock["files"])
        self.assertEqual(freeze._stamp(close_five), moved.CLOSE_FIVE_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-close-five.lock.json").read_bytes()),
                         dict(lock, files=close_five, id=moved.CLOSE_FIVE_PIN))
        close_four = moved.close_four_inventory(lock["files"])
        self.assertEqual(freeze._stamp(close_four), moved.CLOSE_FOUR_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-close-four.lock.json").read_bytes()),
                         dict(lock, files=close_four, id=moved.CLOSE_FOUR_PIN))
        close_three = moved.close_three_inventory(lock["files"])
        self.assertEqual(freeze._stamp(close_three), moved.CLOSE_THREE_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-close-three.lock.json").read_bytes()),
                         dict(lock, files=close_three, id=moved.CLOSE_THREE_PIN))
        close_two = moved.close_two_inventory(lock["files"])
        self.assertEqual(freeze._stamp(close_two), moved.CLOSE_TWO_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-close-two.lock.json").read_bytes()),
                         dict(lock, files=close_two, id=moved.CLOSE_TWO_PIN))
        close_one = moved.close_one_inventory(lock["files"])
        self.assertEqual(freeze._stamp(close_one), moved.CLOSE_ONE_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-close-one.lock.json").read_bytes()),
                         dict(lock, files=close_one, id=moved.CLOSE_ONE_PIN))
        cost_prefix = moved.cost_prefix_inventory(lock["files"])
        self.assertEqual(freeze._stamp(cost_prefix), moved.COST_PREFIX_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-cost-prefix.lock.json").read_bytes()),
                         dict(lock, files=cost_prefix, id=moved.COST_PREFIX_PIN))
        measurement_rates = moved.measurement_rates_inventory(lock["files"])
        self.assertEqual(freeze._stamp(measurement_rates), moved.MEASUREMENT_RATES_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-measurement-rates.lock.json").read_bytes()),
                         dict(lock, files=measurement_rates, id=moved.MEASUREMENT_RATES_PIN))
        training_contacts = moved.training_contacts_inventory(lock["files"])
        self.assertEqual(freeze._stamp(training_contacts), moved.TRAINING_CONTACTS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-training-contacts.lock.json").read_bytes()),
                         dict(lock, files=training_contacts, id=moved.TRAINING_CONTACTS_PIN))
        empty_keys = moved.empty_keys_inventory(lock["files"])
        self.assertEqual(freeze._stamp(empty_keys), moved.EMPTY_KEYS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-empty-keys.lock.json").read_bytes()),
                         dict(lock, files=empty_keys, id=moved.EMPTY_KEYS_PIN))
        keyed_optimum = moved.keyed_optimum_inventory(lock["files"])
        self.assertEqual(freeze._stamp(keyed_optimum), moved.KEYED_OPTIMUM_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-keyed-optimum.lock.json").read_bytes()),
                         dict(lock, files=keyed_optimum, id=moved.KEYED_OPTIMUM_PIN))
        prior_status = moved.prior_status_inventory(lock["files"])
        self.assertEqual(freeze._stamp(prior_status), moved.PRIOR_STATUS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-prior-status.lock.json").read_bytes()),
                         dict(lock, files=prior_status, id=moved.PRIOR_STATUS_PIN))
        keyed_types = moved.keyed_types_inventory(lock["files"])
        self.assertEqual(freeze._stamp(keyed_types), moved.KEYED_TYPES_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-keyed-types.lock.json").read_bytes()),
                         dict(lock, files=keyed_types, id=moved.KEYED_TYPES_PIN))
        paired_time = moved.paired_time_inventory(lock["files"])
        self.assertEqual(freeze._stamp(paired_time), moved.PAIRED_TIME_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-paired-time.lock.json").read_bytes()),
                         dict(lock, files=paired_time, id=moved.PAIRED_TIME_PIN))
        revision_source = moved.revision_source_inventory(lock["files"])
        self.assertEqual(freeze._stamp(revision_source), moved.REVISION_SOURCE_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-revision-source.lock.json").read_bytes()),
                         dict(lock, files=revision_source, id=moved.REVISION_SOURCE_PIN))
        keyed_rational = moved.keyed_rational_inventory(lock["files"])
        self.assertEqual(freeze._stamp(keyed_rational), moved.KEYED_RATIONAL_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-keyed-rational.lock.json").read_bytes()),
                         dict(lock, files=keyed_rational, id=moved.KEYED_RATIONAL_PIN))
        keyed_domain = moved.keyed_domain_inventory(lock["files"])
        self.assertEqual(freeze._stamp(keyed_domain), moved.KEYED_DOMAIN_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-keyed-domain.lock.json").read_bytes()),
                         dict(lock, files=keyed_domain, id=moved.KEYED_DOMAIN_PIN))
        scale_registration = moved.scale_registration_inventory(lock["files"])
        self.assertEqual(freeze._stamp(scale_registration), moved.SCALE_REGISTRATION_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-scale-registration.lock.json").read_bytes()),
                         dict(lock, files=scale_registration, id=moved.SCALE_REGISTRATION_PIN))
        vector_claims = moved.vector_claims_inventory(lock["files"])
        self.assertEqual(freeze._stamp(vector_claims), moved.VECTOR_CLAIMS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-vector-claims.lock.json").read_bytes()),
                         dict(lock, files=vector_claims, id=moved.VECTOR_CLAIMS_PIN))
        translation_fields = moved.translation_fields_inventory(lock["files"])
        self.assertEqual(freeze._stamp(translation_fields), moved.TRANSLATION_FIELDS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-translation-fields.lock.json").read_bytes()),
                         dict(lock, files=translation_fields, id=moved.TRANSLATION_FIELDS_PIN))
        replay_diff = moved.replay_diff_inventory(lock["files"])
        self.assertEqual(freeze._stamp(replay_diff), moved.REPLAY_DIFF_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-replay-diff.lock.json").read_bytes()),
                         dict(lock, files=replay_diff, id=moved.REPLAY_DIFF_PIN))
        key_visits = moved.key_visits_inventory(lock["files"])
        self.assertEqual(freeze._stamp(key_visits), moved.KEY_VISITS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-key-visits.lock.json").read_bytes()),
                         dict(lock, files=key_visits, id=moved.KEY_VISITS_PIN))
        contacts = moved.contacts_inventory(lock["files"])
        self.assertEqual(freeze._stamp(contacts), moved.CONTACTS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-contacts.lock.json").read_bytes()),
                         dict(lock, files=contacts, id=moved.CONTACTS_PIN))
        delivery_json = moved.delivery_json_inventory(lock["files"])
        self.assertEqual(freeze._stamp(delivery_json), moved.DELIVERY_JSON_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-delivery-json.lock.json").read_bytes()),
                         dict(lock, files=delivery_json, id=moved.DELIVERY_JSON_PIN))
        delivery_archive = moved.delivery_archive_inventory(lock["files"])
        self.assertEqual(freeze._stamp(delivery_archive), moved.DELIVERY_ARCHIVE_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-delivery-archive.lock.json").read_bytes()),
                         dict(lock, files=delivery_archive, id=moved.DELIVERY_ARCHIVE_PIN))
        output_claims = moved.output_claims_inventory(lock["files"])
        self.assertEqual(freeze._stamp(output_claims), moved.OUTPUT_CLAIMS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-output-claims.lock.json").read_bytes()),
                         dict(lock, files=output_claims, id=moved.OUTPUT_CLAIMS_PIN))
        expected = moved.expected_inventory(lock["files"])
        self.assertEqual(freeze._stamp(expected), moved.EXPECTED_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-expected.lock.json").read_bytes()),
                         dict(lock, files=expected, id=moved.EXPECTED_PIN))
        cost_scans = moved.cost_scans_inventory(lock["files"])
        self.assertEqual(freeze._stamp(cost_scans), moved.COST_SCANS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-cost-scans.lock.json").read_bytes()),
                         dict(lock, files=cost_scans, id=moved.COST_SCANS_PIN))
        exchange_limits = moved.exchange_limits_inventory(lock["files"])
        self.assertEqual(freeze._stamp(exchange_limits), moved.EXCHANGE_LIMITS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-exchange-limits.lock.json").read_bytes()),
                         dict(lock, files=exchange_limits, id=moved.EXCHANGE_LIMITS_PIN))
        metered = moved.metered_inventory(lock["files"])
        self.assertEqual(freeze._stamp(metered), moved.METERED_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-metered.lock.json").read_bytes()),
                         dict(lock, files=metered, id=moved.METERED_PIN))
        keyed = moved.keyed_inventory(lock["files"])
        self.assertEqual(freeze._stamp(keyed), moved.KEYED_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-keyed.lock.json").read_bytes()),
                         dict(lock, files=keyed, id=moved.KEYED_PIN))
        delivery_link = moved.delivery_link_inventory(lock["files"])
        self.assertEqual(freeze._stamp(delivery_link), moved.DELIVERY_LINK_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-delivery-link.lock.json").read_bytes()),
                         dict(lock, files=delivery_link, id=moved.DELIVERY_LINK_PIN))
        fixed_events = moved.fixed_events_inventory(lock["files"])
        self.assertEqual(freeze._stamp(fixed_events), moved.FIXED_EVENTS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-fixed-events.lock.json").read_bytes()),
                         dict(lock, files=fixed_events, id=moved.FIXED_EVENTS_PIN))
        transition = moved.transition_inventory(lock["files"])
        self.assertEqual(freeze._stamp(transition), moved.TRANSITION_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-transition.lock.json").read_bytes()),
                         dict(lock, files=transition, id=moved.TRANSITION_PIN))
        conflict = moved.conflict_inventory(lock["files"])
        self.assertEqual(freeze._stamp(conflict), moved.CONFLICT_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-conflict.lock.json").read_bytes()),
                         dict(lock, files=conflict, id=moved.CONFLICT_PIN))
        jsp_platform = moved.jsp_platform_inventory(lock["files"])
        self.assertEqual(freeze._stamp(jsp_platform), moved.JSP_PLATFORM_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-jsp-platform.lock.json").read_bytes()),
                         dict(lock, files=jsp_platform, id=moved.JSP_PLATFORM_PIN))
        box_exchange = moved.box_exchange_inventory(lock["files"])
        self.assertEqual(freeze._stamp(box_exchange), moved.BOX_EXCHANGE_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-box-exchange.lock.json").read_bytes()),
                         dict(lock, files=box_exchange, id=moved.BOX_EXCHANGE_PIN))
        revision_archive = moved.revision_archive_inventory(lock["files"])
        self.assertEqual(freeze._stamp(revision_archive), moved.REVISION_ARCHIVE_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-revision-archive.lock.json").read_bytes()),
                         dict(lock, files=revision_archive, id=moved.REVISION_ARCHIVE_PIN))
        gate_repair = moved.gate_repair_inventory(lock["files"])
        self.assertEqual(freeze._stamp(gate_repair), moved.GATE_REPAIR_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-gate-repair.lock.json").read_bytes()),
                         dict(lock, files=gate_repair, id=moved.GATE_REPAIR_PIN))
        live_grant = moved.live_grant_inventory(lock["files"])
        self.assertEqual(freeze._stamp(live_grant), moved.LIVE_GRANT_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-live-grant.lock.json").read_bytes()),
                         dict(lock, files=live_grant, id=moved.LIVE_GRANT_PIN))
        mathlib_test = moved.mathlib_test_inventory(lock["files"])
        self.assertEqual(freeze._stamp(mathlib_test), moved.MATHLIB_TEST_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-mathlib-test.lock.json").read_bytes()),
                         dict(lock, files=mathlib_test, id=moved.MATHLIB_TEST_PIN))
        named = moved.named_inventory(lock["files"])
        self.assertEqual(freeze._stamp(named), moved.NAMED_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-named.lock.json").read_bytes()),
                         dict(lock, files=named, id=moved.NAMED_PIN))
        extension = moved.extension_inventory(lock["files"])
        self.assertEqual(freeze._stamp(extension), moved.EXTENSION_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-extension.lock.json").read_bytes()),
                         dict(lock, files=extension, id=moved.EXTENSION_PIN))
        repair = moved.repair_inventory(lock["files"])
        self.assertEqual(freeze._stamp(repair), moved.REPAIR_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-repair.lock.json").read_bytes()),
                         dict(lock, files=repair, id=moved.REPAIR_PIN))
        intent = moved.intent_inventory(lock["files"])
        self.assertEqual(freeze._stamp(intent), moved.INTENT_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-intent.lock.json").read_bytes()),
                         dict(lock, files=intent, id=moved.INTENT_PIN))
        source_order = moved.source_order_inventory(lock["files"])
        self.assertEqual(freeze._stamp(source_order), moved.SOURCE_ORDER_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-source-order.lock.json").read_bytes()),
                         dict(lock, files=source_order, id=moved.SOURCE_ORDER_PIN))
        dynamic = moved.dynamic_inventory(lock["files"])
        self.assertEqual(freeze._stamp(dynamic), moved.DYNAMIC_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-dynamic.lock.json").read_bytes()),
                         dict(lock, files=dynamic, id=moved.DYNAMIC_PIN))
        paired = moved.paired_inventory(lock["files"])
        self.assertEqual(freeze._stamp(paired), moved.PAIRED_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-paired.lock.json").read_bytes()),
                         dict(lock, files=paired, id=moved.PAIRED_PIN))
        withdrawal = moved.withdrawal_inventory(lock["files"])
        self.assertEqual(freeze._stamp(withdrawal), moved.WITHDRAWAL_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-withdrawal.lock.json").read_bytes()),
                         dict(lock, files=withdrawal, id=moved.WITHDRAWAL_PIN))
        units = moved.unit_order_inventory(lock["files"])
        self.assertEqual(freeze._stamp(units), moved.UNIT_ORDER_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-unit-order.lock.json").read_bytes()),
                         dict(lock, files=units, id=moved.UNIT_ORDER_PIN))
        reviewed = moved.cost_review_inventory(lock["files"])
        self.assertEqual(freeze._stamp(reviewed), moved.COST_REVIEW_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-cost-review.lock.json").read_bytes()),
                         dict(lock, files=reviewed, id=moved.COST_REVIEW_PIN))
        platform = moved.platform_inventory(lock["files"])
        self.assertEqual(freeze._stamp(platform), moved.PLATFORM_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-platform.lock.json").read_bytes()),
                         dict(lock, files=platform, id=moved.PLATFORM_PIN))
        measurements = moved.measurement_inventory(lock["files"])
        self.assertEqual(freeze._stamp(measurements), moved.MEASUREMENT_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-measurements.lock.json").read_bytes()),
                         dict(lock, files=measurements, id=moved.MEASUREMENT_PIN))
        finite = moved.finite_inventory(lock["files"])
        self.assertEqual(freeze._stamp(finite), moved.FINITE_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-finite.lock.json").read_bytes()),
                         dict(lock, files=finite, id=moved.FINITE_PIN))
        reach = moved.reach_inventory(lock["files"])
        self.assertEqual(freeze._stamp(reach), moved.REACH_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-reachability.lock.json").read_bytes()),
                         dict(lock, files=reach, id=moved.REACH_PIN))
        single = moved.single_open_inventory(lock["files"])
        self.assertEqual(freeze._stamp(single), moved.SINGLE_OPEN_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-single-open.lock.json").read_bytes()),
                         dict(lock, files=single, id=moved.SINGLE_OPEN_PIN))
        cost = moved.cost_inventory(lock["files"])
        self.assertEqual(freeze._stamp(cost), moved.COST_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-task-cost.lock.json").read_bytes()),
                         dict(lock, files=cost, id=moved.COST_PIN))
        order = moved.order_inventory(lock["files"])
        self.assertEqual(freeze._stamp(order), moved.ORDER_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-vector-order.lock.json").read_bytes()),
                         dict(lock, files=order, id=moved.ORDER_PIN))
        vector = moved.vector_domain_inventory(lock["files"])
        self.assertEqual(freeze._stamp(vector), moved.VECTOR_DOMAIN_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-vector-domains.lock.json").read_bytes()),
                         dict(lock, files=vector, id=moved.VECTOR_DOMAIN_PIN))
        domains = moved.domain_inventory(lock["files"])
        self.assertEqual(freeze._stamp(domains), moved.DOMAIN_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-domains.lock.json").read_bytes()),
                         dict(lock, files=domains, id=moved.DOMAIN_PIN))
        previous = moved.handoff_inventory(lock["files"])
        self.assertEqual(freeze._stamp(previous), moved.HANDOFF_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-handoff.lock.json").read_bytes()),
                         dict(lock, files=previous, id=moved.HANDOFF_PIN))
        for name in (*moved.DOMAIN_SOURCES, *moved.DOMAIN_EDITS, *moved.VECTOR_DOMAIN_EDITS,
                     *moved.ORDER_SOURCES, *moved.COST_SOURCES, *moved.SINGLE_OPEN_SOURCES,
                     *moved.SINGLE_OPEN_EDITS, *moved.REACH_SOURCES, *moved.REACH_EDITS,
                     *moved.FINITE_SOURCES, *moved.MEASUREMENT_SOURCES, *moved.PLATFORM_SOURCES,
                     *moved.COST_REVIEW_SOURCES, *moved.UNIT_ORDER_EDITS,
                     *moved.WITHDRAWAL_SOURCES, *moved.WITHDRAWAL_EDITS, *moved.PAIRED_SOURCES,
                     *moved.DYNAMIC_SOURCES, *moved.DYNAMIC_EDITS,
                     *moved.SOURCE_ORDER_SOURCES, *moved.SOURCE_ORDER_EDITS,
                     *moved.INTENT_SOURCES,
                     *moved.REPAIR_SOURCES,
                     *moved.EXTENSION_SOURCES,
                     *moved.NAMED_SOURCES, *moved.NAMED_EDITS,
                     *moved.MATHLIB_TEST_EDITS,
                     *moved.LIVE_GRANT_SOURCES, *moved.LIVE_GRANT_EDITS,
                     *moved.GATE_REPAIR_EDITS,
                     *moved.REVISION_ARCHIVE_SOURCES, *moved.REVISION_ARCHIVE_EDITS,
                     *moved.BOX_EXCHANGE_SOURCES, *moved.BOX_EXCHANGE_EDITS,
                     *moved.JSP_PLATFORM_SOURCES,
                     *moved.CONFLICT_SOURCES, *moved.CONFLICT_EDITS,
                     *moved.TRANSITION_SOURCES, *moved.TRANSITION_EDITS,
                     *moved.FIXED_EVENTS_SOURCES,
                     *moved.DELIVERY_LINK_SOURCES, *moved.DELIVERY_LINK_EDITS,
                     *moved.KEYED_SOURCES, *moved.KEYED_EDITS,
                     *moved.METERED_SOURCES, *moved.METERED_EDITS,
                     *moved.EXCHANGE_LIMITS_SOURCES, *moved.EXCHANGE_LIMITS_EDITS,
                     *moved.COST_SCANS_SOURCES, *moved.COST_SCANS_EDITS,
                     *moved.EXPECTED_SOURCES, *moved.EXPECTED_EDITS,
                     *moved.OUTPUT_CLAIMS_SOURCES, *moved.OUTPUT_CLAIMS_EDITS,
                     *moved.DELIVERY_ARCHIVE_SOURCES, *moved.DELIVERY_ARCHIVE_EDITS,
                     *moved.DELIVERY_JSON_EDITS,
                     *moved.CONTACTS_SOURCES, *moved.CONTACTS_EDITS,
                     *moved.KEY_VISITS_SOURCES, *moved.KEY_VISITS_EDITS,
                     *moved.REPLAY_DIFF_SOURCES, *moved.REPLAY_DIFF_EDITS,
                     *moved.TRANSLATION_FIELDS_SOURCES, *moved.TRANSLATION_FIELDS_EDITS,
                     *moved.VECTOR_CLAIMS_SOURCES, *moved.VECTOR_CLAIMS_EDITS,
                     *moved.SCALE_REGISTRATION_SOURCES, *moved.SCALE_REGISTRATION_EDITS,
                     *moved.KEYED_DOMAIN_SOURCES, *moved.KEYED_DOMAIN_EDITS,
                     *moved.KEYED_RATIONAL_SOURCES, *moved.KEYED_RATIONAL_EDITS,
                     *moved.REVISION_SOURCE_SOURCES, *moved.REVISION_SOURCE_EDITS,
                     *moved.PAIRED_TIME_SOURCES, *moved.PAIRED_TIME_EDITS,
                     *moved.KEYED_TYPES_SOURCES, *moved.KEYED_TYPES_EDITS,
                     *moved.PRIOR_STATUS_EDITS,
                     *moved.KEYED_OPTIMUM_SOURCES, *moved.KEYED_OPTIMUM_EDITS,
                     *moved.EMPTY_KEYS_EDITS,
                     *moved.TRAINING_CONTACTS_EDITS,
                     *moved.MEASUREMENT_RATES_SOURCES, *moved.MEASUREMENT_RATES_EDITS,
                     *moved.COST_PREFIX_SOURCES, *moved.COST_PREFIX_EDITS,
                     *moved.CLOSE_ONE_SOURCES,
                     *moved.CLOSE_TWO_SOURCES,
                     *moved.CLOSE_THREE_SOURCES,
                     *moved.CLOSE_FOUR_SOURCES,
                     *moved.CLOSE_FIVE_SOURCES,
                     *moved.CLOSE_SIX_SOURCES,
                     *moved.CLOSE_SEVEN_SOURCES,
                     *moved.CLOSE_EIGHT_SOURCES, *moved.CLOSE_EIGHT_EDITS,
                     *moved.RETENTION_SOURCES, *moved.RETENTION_EDITS,
                     *moved.CLOSE_NINE_SOURCES, *moved.CLOSE_NINE_EDITS,
                     *moved.EXPIRY_SOURCES, *moved.EXPIRY_EDITS,
                     *moved.GRANT_LOCK_SOURCES, *moved.GRANT_LOCK_EDITS,
                     *moved.RETENTION_REVIEW_SOURCES, *moved.RETENTION_REVIEW_EDITS,
                     *moved.RETENTION_DELIVERY_SOURCES, *moved.RETENTION_DELIVERY_EDITS,
                     *moved.RETENTION_BACKUP_SOURCES, *moved.RETENTION_BACKUP_EDITS,
                     *moved.QUEUE_WORK_SOURCES, *moved.QUEUE_WORK_EDITS,
                     *moved.DESCENT_SOURCES, *moved.DESCENT_EDITS,
                     *moved.REAL_BOUNDS_SOURCES, *moved.REAL_BOUNDS_EDITS,
                     *moved.HISTORY_POLICIES_SOURCES, *moved.HISTORY_POLICIES_EDITS,
                     *moved.BELLMAN_SOURCES, *moved.BELLMAN_EDITS,
                     *moved.BENDERS_SOURCES, *moved.BENDERS_EDITS,
                     *moved.OBSERVATION_TIMING_SOURCES, *moved.OBSERVATION_TIMING_EDITS,
                     *moved.PATH_EXECUTION_SOURCES, *moved.PATH_EXECUTION_EDITS,
                     *moved.STACK_EXECUTION_SOURCES, *moved.STACK_EXECUTION_EDITS,
                     *moved.STACK_PATHS_SOURCES, *moved.STACK_PATHS_EDITS,
                     *moved.FAMILY_COST_SOURCES, *moved.FAMILY_COST_EDITS,
                     *moved.VECTOR_FOLD_SOURCES, *moved.VECTOR_FOLD_EDITS,
                     *moved.PREFIX_COMPARISON_SOURCES, *moved.PREFIX_COMPARISON_EDITS,
                     *moved.STACK_REFINEMENT_SOURCES, *moved.STACK_REFINEMENT_EDITS,
                     *moved.FAMILY_REVISIONS_SOURCES, *moved.FAMILY_REVISIONS_EDITS,
                     *moved.EXACT_COMPARISON_SOURCES, *moved.EXACT_COMPARISON_EDITS,
                     *moved.TABLE_WORK_SOURCES, *moved.TABLE_WORK_EDITS,
                     *moved.NEIGHBORHOOD_REVISIONS_SOURCES, *moved.NEIGHBORHOOD_REVISIONS_EDITS,
                     *moved.M2_LEDGER_SOURCES, *moved.M2_LEDGER_EDITS,
                     *moved.FAMILY_GRAPH_SOURCES, *moved.FAMILY_GRAPH_EDITS,
                     *moved.SOURCE_GOALS_SOURCES, *moved.SOURCE_GOALS_EDITS,
                     *moved.RATIO_GOALS_SOURCES, *moved.RATIO_GOALS_EDITS,
                     *moved.STACK_AGGREGATES_SOURCES, *moved.STACK_AGGREGATES_EDITS,
                     *moved.BRANCH_GOALS_SOURCES, *moved.BRANCH_GOALS_EDITS,
                     *moved.INDIRECT_GOALS_SOURCES, *moved.INDIRECT_GOALS_EDITS,
                     *moved.FAMILY_REUSE_SOURCES, *moved.FAMILY_REUSE_EDITS,
                     *moved.LOCAL_RANGES_SOURCES, *moved.LOCAL_RANGES_EDITS,
                     *moved.ARRAY_FACTS_SOURCES, *moved.ARRAY_FACTS_EDITS, *moved.REPLAY_TEST_EDITS,
                     *moved.QUEUE_SOURCE_SOURCES, *moved.QUEUE_SOURCE_EDITS, *moved.REPLACEMENT_EDITS,
                     *moved.QUEUE_EXEC_SOURCES, *moved.QUEUE_EXEC_EDITS,
                     *moved.HAMMING_SOURCES, *moved.HAMMING_EDITS,
                     *moved.PREVIEW_SOURCES, *moved.PREVIEW_EDITS,
                     *moved.COMPOSE_SOURCES, *moved.COMPOSE_EDITS,
                     *moved.LAUNCH_SOURCES, *moved.LAUNCH_EDITS,
                     *moved.SERIES_SOURCES, *moved.SERIES_EDITS, *moved.SESSION_SOURCES, *moved.TRANSFER_SOURCES, *moved.HOST_BUDGET_SOURCES):
            changed = dict(lock["files"])
            del changed[name]
            with self.subTest(missing=name), self.assertRaises(Mismatch):
                moved.predecessor(changed)
            changed[name] = "0"*64
            with self.subTest(changed=name), self.assertRaises(Mismatch):
                moved.predecessor(changed)

    def test_original_baseline_diff_is_just_the_requirement_index(self):
        lock = json.loads((ROOT / freeze.LOCK).read_bytes())
        self.assertEqual(PIN, moved.CURRENT)
        self.assertEqual(freeze._stamp(lock["files"]), moved.CURRENT)
        previous = moved.branch_client_inventory(lock["files"])
        self.assertEqual(freeze._stamp(previous), moved.BRANCH_CLIENT_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-branch-client.lock.json").read_bytes()),
                         dict(lock, files=previous, id=moved.BRANCH_CLIENT_PIN))
        task = moved.task_diagnostic_inventory(lock["files"])
        self.assertEqual(freeze._stamp(task), moved.TASK_DIAGNOSTIC_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-task-diagnostics.lock.json").read_bytes()),
                         dict(lock, files=task, id=moved.TASK_DIAGNOSTIC_PIN))
        agent_host = moved.agent_host_inventory(lock["files"])
        self.assertEqual(freeze._stamp(agent_host), moved.AGENT_HOST_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-agent-host.lock.json").read_bytes()),
                         dict(lock, files=agent_host, id=moved.AGENT_HOST_PIN))
        privacy = moved.privacy_inventory(lock["files"])
        self.assertEqual(freeze._stamp(privacy), moved.PRIVACY_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-agent-privacy.lock.json").read_bytes()),
                         dict(lock, files=privacy, id=moved.PRIVACY_PIN))
        discovery = moved.discovery_inventory(lock["files"])
        self.assertEqual(freeze._stamp(discovery), moved.DISCOVERY_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-discovery.lock.json").read_bytes()),
                         dict(lock, files=discovery, id=moved.DISCOVERY_PIN))
        reglog = moved.reglog_inventory(lock["files"])
        self.assertEqual(freeze._stamp(reglog), moved.REGLOG_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-reglog.lock.json").read_bytes()),
                         dict(lock, files=reglog, id=moved.REGLOG_PIN))
        recourse = moved.recourse_inventory(lock["files"])
        self.assertEqual(freeze._stamp(recourse), moved.RECOURSE_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-recourse.lock.json").read_bytes()),
                         dict(lock, files=recourse, id=moved.RECOURSE_PIN))
        information = moved.information_inventory(lock["files"])
        self.assertEqual(freeze._stamp(information), moved.INFORMATION_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-information.lock.json").read_bytes()),
                         dict(lock, files=information, id=moved.INFORMATION_PIN))
        gate = moved.gate_inventory(lock["files"])
        self.assertEqual(freeze._stamp(gate), moved.GATE_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-gate.lock.json").read_bytes()),
                         dict(lock, files=gate, id=moved.GATE_PIN))
        path_audit = moved.path_audit_inventory(lock["files"])
        self.assertEqual(freeze._stamp(path_audit), moved.PATH_AUDIT_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-path-audit.lock.json").read_bytes()),
                         dict(lock, files=path_audit, id=moved.PATH_AUDIT_PIN))
        revocation = moved.revocation_inventory(lock["files"])
        self.assertEqual(freeze._stamp(revocation), moved.REVOCATION_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-revocation.lock.json").read_bytes()),
                         dict(lock, files=revocation, id=moved.REVOCATION_PIN))
        audit = moved.audit_inventory(lock["files"])
        self.assertEqual(freeze._stamp(audit), moved.AUDIT_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-audit.lock.json").read_bytes()),
                         dict(lock, files=audit, id=moved.AUDIT_PIN))
        wire = moved.wire_inventory(lock["files"])
        self.assertEqual(freeze._stamp(wire), moved.WIRE_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-wire.lock.json").read_bytes()),
                         dict(lock, files=wire, id=moved.WIRE_PIN))
        policy = moved.policy_inventory(lock["files"])
        self.assertEqual(freeze._stamp(policy), moved.POLICY_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-policy.lock.json").read_bytes()),
                         dict(lock, files=policy, id=moved.POLICY_PIN))
        enclosure = moved.enclosure_inventory(lock["files"])
        self.assertEqual(freeze._stamp(enclosure), moved.ENCLOSURE_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-enclosure.lock.json").read_bytes()),
                         dict(lock, files=enclosure, id=moved.ENCLOSURE_PIN))
        sound = moved.sound_inventory(lock["files"])
        self.assertEqual(freeze._stamp(sound), moved.SOUND_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-sound.lock.json").read_bytes()),
                         dict(lock, files=sound, id=moved.SOUND_PIN))
        queue = moved.queue_inventory(lock["files"])
        self.assertEqual(freeze._stamp(queue), moved.QUEUE_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-queue.lock.json").read_bytes()),
                         dict(lock, files=queue, id=moved.QUEUE_PIN))
        frontier = moved.frontier_inventory(lock["files"])
        self.assertEqual(freeze._stamp(frontier), moved.FRONTIER_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-frontier.lock.json").read_bytes()),
                         dict(lock, files=frontier, id=moved.FRONTIER_PIN))
        change = moved.change_inventory(lock["files"])
        self.assertEqual(freeze._stamp(change), moved.CHANGE_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-changes.lock.json").read_bytes()),
                         dict(lock, files=change, id=moved.CHANGE_PIN))
        monitor = moved.monitor_inventory(lock["files"])
        self.assertEqual(freeze._stamp(monitor), moved.MONITOR_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-monitor.lock.json").read_bytes()),
                         dict(lock, files=monitor, id=moved.MONITOR_PIN))
        cut = moved.cut_inventory(lock["files"])
        self.assertEqual(freeze._stamp(cut), moved.CUT_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-cut.lock.json").read_bytes()),
                         dict(lock, files=cut, id=moved.CUT_PIN))
        surface = moved.surface_inventory(lock["files"])
        self.assertEqual(freeze._stamp(surface), moved.SURFACE_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-surface.lock.json").read_bytes()),
                         dict(lock, files=surface, id=moved.SURFACE_PIN))
        structured = moved.structured_inventory(lock["files"])
        self.assertEqual(freeze._stamp(structured), moved.STRUCTURED_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-structured.lock.json").read_bytes()),
                         dict(lock, files=structured, id=moved.STRUCTURED_PIN))
        table = moved.table_inventory(lock["files"])
        self.assertEqual(freeze._stamp(table), moved.TABLE_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-table.lock.json").read_bytes()),
                         dict(lock, files=table, id=moved.TABLE_PIN))
        review = moved.m1_review_inventory(lock["files"])
        self.assertEqual(freeze._stamp(review), moved.M1_REVIEW_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-m1-review.lock.json").read_bytes()),
                         dict(lock, files=review, id=moved.M1_REVIEW_PIN))
        frames = moved.frames_inventory(lock["files"])
        self.assertEqual(freeze._stamp(frames), moved.FRAMES_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-frames.lock.json").read_bytes()),
                         dict(lock, files=frames, id=moved.FRAMES_PIN))
        stop = moved.stop_inventory(lock["files"])
        self.assertEqual(freeze._stamp(stop), moved.STOP_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-stop.lock.json").read_bytes()),
                         dict(lock, files=stop, id=moved.STOP_PIN))
        regression = moved.regression_inventory(lock["files"])
        self.assertEqual(freeze._stamp(regression), moved.REGRESSION_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-regression.lock.json").read_bytes()),
                         dict(lock, files=regression, id=moved.REGRESSION_PIN))
        dimensions = moved.dimensions_inventory(lock["files"])
        self.assertEqual(freeze._stamp(dimensions), moved.DIMENSIONS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-dimensions.lock.json").read_bytes()),
                         dict(lock, files=dimensions, id=moved.DIMENSIONS_PIN))
        guard = moved.guard_inventory(lock["files"])
        self.assertEqual(freeze._stamp(guard), moved.GUARD_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-guard.lock.json").read_bytes()),
                         dict(lock, files=guard, id=moved.GUARD_PIN))
        local = moved.local_inventory(lock["files"])
        self.assertEqual(freeze._stamp(local), moved.LOCAL_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-local.lock.json").read_bytes()),
                         dict(lock, files=local, id=moved.LOCAL_PIN))
        inputs = moved.input_inventory(lock["files"])
        self.assertEqual(freeze._stamp(inputs), moved.INPUT_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-inputs.lock.json").read_bytes()),
                         dict(lock, files=inputs, id=moved.INPUT_PIN))
        scope = moved.scope_inventory(lock["files"])
        self.assertEqual(freeze._stamp(scope), moved.SCOPE_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-scopes.lock.json").read_bytes()),
                         dict(lock, files=scope, id=moved.SCOPE_PIN))
        task = moved.task_inventory(lock["files"])
        self.assertEqual(freeze._stamp(task), moved.TASK_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-tasks.lock.json").read_bytes()),
                         dict(lock, files=task, id=moved.TASK_PIN))
        strict = moved.strict_inventory(lock["files"])
        self.assertEqual(freeze._stamp(strict), moved.STRICT_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-strict.lock.json").read_bytes()),
                         dict(lock, files=strict, id=moved.STRICT_PIN))
        methods = moved.methods_inventory(lock["files"])
        self.assertEqual(freeze._stamp(methods), moved.METHODS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-methods.lock.json").read_bytes()),
                         dict(lock, files=methods, id=moved.METHODS_PIN))
        link = moved.link_inventory(lock["files"])
        self.assertEqual(freeze._stamp(link), moved.LINK_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-face-link.lock.json").read_bytes()),
                         dict(lock, files=link, id=moved.LINK_PIN))
        face = moved.face_inventory(lock["files"])
        self.assertEqual(freeze._stamp(face), moved.FACE_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-face.lock.json").read_bytes()),
                         dict(lock, files=face, id=moved.FACE_PIN))
        trial = moved.trial_inventory(lock["files"])
        self.assertEqual(freeze._stamp(trial), moved.TRIAL_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-trial.lock.json").read_bytes()),
                         dict(lock, files=trial, id=moved.TRIAL_PIN))
        agent = moved.agent_inventory(lock["files"])
        self.assertEqual(freeze._stamp(agent), moved.AGENT_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-agent.lock.json").read_bytes()),
                         dict(lock, files=agent, id=moved.AGENT_PIN))
        review = moved.review_inventory(lock["files"])
        self.assertEqual(freeze._stamp(review), moved.REVIEW_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-review.lock.json").read_bytes()),
                         dict(lock, files=review, id=moved.REVIEW_PIN))
        branch = moved.branch_inventory(lock["files"])
        self.assertEqual(freeze._stamp(branch), moved.BRANCH_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-branch.lock.json").read_bytes()),
                         dict(lock, files=branch, id=moved.BRANCH_PIN))
        symbolic = moved.symbolic_inventory(lock["files"])
        self.assertEqual(freeze._stamp(symbolic), moved.SYMBOLIC_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-symbolic.lock.json").read_bytes()),
                         dict(lock, files=symbolic, id=moved.SYMBOLIC_PIN))
        mps = moved.mps_inventory(lock["files"])
        self.assertEqual(freeze._stamp(mps), moved.MPS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-mps.lock.json").read_bytes()),
                         dict(lock, files=mps, id=moved.MPS_PIN))
        replication = moved.replication_inventory(lock["files"])
        self.assertEqual(freeze._stamp(replication), moved.REPLICATION_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-replication.lock.json").read_bytes()),
                         dict(lock, files=replication, id=moved.REPLICATION_PIN))
        dispatch = moved.dispatch_inventory(lock["files"])
        self.assertEqual(freeze._stamp(dispatch), moved.DISPATCH_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-dispatch.lock.json").read_bytes()),
                         dict(lock, files=dispatch, id=moved.DISPATCH_PIN))
        reformulation = moved.reformulation_inventory(lock["files"])
        self.assertEqual(freeze._stamp(reformulation), moved.REFORMULATION_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-reformulation.lock.json").read_bytes()),
                         dict(lock, files=reformulation, id=moved.REFORMULATION_PIN))
        ablation = moved.ablation_inventory(lock["files"])
        self.assertEqual(freeze._stamp(ablation), moved.ABLATION_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-ablation.lock.json").read_bytes()),
                         dict(lock, files=ablation, id=moved.ABLATION_PIN))
        session = moved.session_inventory(lock["files"])
        self.assertEqual(freeze._stamp(session), moved.SESSION_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-session.lock.json").read_bytes()),
                         dict(lock, files=session, id=moved.SESSION_PIN))
        gap = moved.gap_inventory(lock["files"])
        self.assertEqual(freeze._stamp(gap), moved.GAP_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-gap.lock.json").read_bytes()),
                         dict(lock, files=gap, id=moved.GAP_PIN))
        paths = moved.paths_inventory(lock["files"])
        self.assertEqual(freeze._stamp(paths), moved.PATHS_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-paths.lock.json").read_bytes()),
                         dict(lock, files=paths, id=moved.PATHS_PIN))
        mapped = moved.map_inventory(lock["files"])
        self.assertEqual(freeze._stamp(mapped), moved.MAP_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-map.lock.json").read_bytes()),
                         dict(lock, files=mapped, id=moved.MAP_PIN))
        separated = moved.separation_inventory(lock["files"])
        self.assertEqual(freeze._stamp(separated), moved.SEPARATION_PIN)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-separation.lock.json").read_bytes()),
                         dict(lock, files=separated, id=moved.SEPARATION_PIN))
        fixed = moved.fixed_inventory(lock["files"])
        self.assertEqual(freeze._stamp(fixed), moved.FIXED)
        self.assertEqual(json.loads((ROOT/"tests/p7/p7-fixed.lock.json").read_bytes()),
                         dict(lock, files=fixed, id=moved.FIXED))
        archived = json.loads((ROOT/"tests/p7/p7-docs.lock.json").read_bytes())
        docs = moved.docs_inventory(lock["files"])
        self.assertEqual(freeze._stamp(docs), moved.DOCS)
        self.assertEqual(archived, dict(lock, files=docs, id=moved.DOCS))
        original = moved.predecessor(lock["files"])
        self.assertEqual(freeze._stamp(original), moved.PREVIOUS)
        self.assertEqual([k for k in original if original[k] != docs[k]], [trace.LOCK])
        inventory, _ = freeze.inventory(ROOT)
        inventory = moved.docs_inventory(inventory)
        for name, (_, expected) in moved.PAIRS.items():
            self.assertEqual(inventory[name], expected, name)

    def test_unreviewed_development_edits(self):
        inventory, _ = freeze.inventory(ROOT)
        for name in [*moved.HANDOFF_SOURCES, *moved.BRANCH_CLIENT_EDITS, *moved.TASK_DIAGNOSTIC_EDITS, *moved.HOST_DIAGNOSTIC_EDITS, *moved.PRIVACY_EDITS, *moved.DISCOVERY_SOURCES, *moved.DISCOVERY_EDITS, *moved.REGRESSION_AUDIT_SOURCES, *moved.REGRESSION_AUDIT_EDITS, *moved.RECOURSE_SOURCES, *moved.RECOURSE_EDITS, *moved.INFORMATION_SOURCES, *moved.INFORMATION_EDITS, *moved.GATE_SOURCES, *moved.GATE_EDITS, *moved.PATH_AUDIT_EDITS, *moved.REVOCATION_SOURCES, *moved.REVOCATION_EDITS, *moved.AUDIT_SOURCES, *moved.AUDIT_EDITS, *moved.WIRE_SOURCES, *moved.WIRE_EDITS, *moved.POLICY_SOURCES, *moved.POLICY_EDITS, *moved.ENCLOSURE_SOURCES, *moved.ENCLOSURE_EDITS, *moved.SOUND_SOURCES, *moved.SOUND_EDITS, *moved.QUEUE_SOURCES, *moved.QUEUE_EDITS, *moved.FRONTIER_SOURCES, *moved.FRONTIER_EDITS, *moved.CHANGE_SOURCES, *moved.CHANGE_EDITS, *moved.MONITOR_SOURCES, *moved.MONITOR_EDITS, *moved.CUT_SOURCES, *moved.CUT_EDITS, *moved.SURFACE_SOURCES, *moved.SURFACE_EDITS, *moved.STRUCTURED_SOURCES, *moved.STRUCTURED_EDITS, *moved.TABLE_SOURCES, *moved.TABLE_EDITS, *moved.REVIEW_EDITS, *moved.FRAME_SOURCES, *moved.FRAME_EDITS,
                     *moved.STOP_SOURCES, *moved.STOP_EDITS,
                     *moved.REGRESSION_SOURCES, *moved.REGRESSION_EDITS,
                     *moved.DIMENSIONS_SOURCES, *moved.DIMENSIONS_EDITS, *moved.GUARD_SOURCES, *moved.GUARD_EDITS, *moved.LOCAL_SOURCES, *moved.LOCAL_EDITS, *moved.INPUT_SOURCES, *moved.INPUT_EDITS, *moved.SCOPE_SOURCES, *moved.TASK_REVISIONS, *moved.STRICT_BOUND, *moved.BRANCH_METHODS, *moved.FACE_LINK, *moved.FACE_TRIAL, *moved.BRANCH_TRIAL,
                     *moved.BRANCH_TRIAL_EDITS, *moved.BRANCH_AGENT,
                     *moved.BRANCH_REVIEW, *moved.BRANCH_REVIEW_EDITS, *moved.BRANCH_BOUND,
                     *moved.SYMBOLIC_MAP, *moved.SYMBOLIC_MAP_EDITS,
                     *moved.MPS_INPUT, *moved.MPS_INPUT_EDITS,
                     *moved.REPLICATION, *moved.REPLICATION_EDITS,
                     *moved.DISPATCH, *moved.DISPATCH_EDITS,
                     *moved.REFORMULATION, *moved.REFORMULATION_EDITS,
                     *moved.ABLATION, *moved.ABLATION_EDITS, *moved.SESSION, *moved.SESSION_EDITS,
                     *moved.RATIO_SEARCH,
                     *moved.PATHS, *moved.PARSER, *moved.STUDY_REPLAY, *moved.FIXED_MAP,
                      *moved.SEPARATION, *moved.ADDED, *moved.DEVELOPMENT]:
            with self.subTest(name=name), self.assertRaises(Mismatch):
                moved.predecessor({**inventory, name:"0"*64})

    def test_recent_sources_cannot_be_omitted_in_historical_reconstruction(self):
        files = json.loads((ROOT / freeze.LOCK).read_bytes())["files"]
        for name in (*moved.HANDOFF_SOURCES, *moved.BRANCH_CLIENT_EDITS, *moved.TASK_DIAGNOSTIC_EDITS, *moved.HOST_DIAGNOSTIC_EDITS, *moved.PRIVACY_EDITS, *moved.DISCOVERY_SOURCES, *moved.DISCOVERY_EDITS, *moved.REGRESSION_AUDIT_SOURCES, *moved.REGRESSION_AUDIT_EDITS, *moved.RECOURSE_SOURCES, *moved.RECOURSE_EDITS, *moved.INFORMATION_SOURCES, *moved.INFORMATION_EDITS, *moved.GATE_SOURCES, *moved.GATE_EDITS, *moved.PATH_AUDIT_EDITS, *moved.REVOCATION_SOURCES, *moved.REVOCATION_EDITS, *moved.AUDIT_SOURCES, *moved.AUDIT_EDITS, *moved.WIRE_SOURCES, *moved.WIRE_EDITS, *moved.POLICY_SOURCES, *moved.POLICY_EDITS, *moved.ENCLOSURE_SOURCES, *moved.ENCLOSURE_EDITS, *moved.SOUND_SOURCES, *moved.SOUND_EDITS, *moved.QUEUE_SOURCES, *moved.QUEUE_EDITS, *moved.FRONTIER_SOURCES, *moved.FRONTIER_EDITS, *moved.CHANGE_SOURCES, *moved.CHANGE_EDITS, *moved.MONITOR_SOURCES, *moved.MONITOR_EDITS, *moved.CUT_SOURCES, *moved.CUT_EDITS, *moved.SURFACE_SOURCES, *moved.SURFACE_EDITS, *moved.STRUCTURED_SOURCES, *moved.STRUCTURED_EDITS, *moved.TABLE_SOURCES, *moved.TABLE_EDITS, *moved.REVIEW_EDITS, *moved.FRAME_SOURCES, *moved.FRAME_EDITS,
                     *moved.STOP_SOURCES, *moved.STOP_EDITS,
                     *moved.REGRESSION_SOURCES, *moved.REGRESSION_EDITS,
                     *moved.DIMENSIONS_SOURCES, *moved.DIMENSIONS_EDITS, *moved.GUARD_SOURCES, *moved.GUARD_EDITS, *moved.LOCAL_SOURCES, *moved.LOCAL_EDITS, *moved.INPUT_SOURCES, *moved.INPUT_EDITS, *moved.SCOPE_SOURCES, *moved.TASK_REVISIONS, *moved.STRICT_BOUND):
            if name == "AGENTS.md":
                # The handoff now enters the reconstruction at the documentation boundary.
                delta = moved.ENGINEERING["public-docs"]["delta"]
                self.assertNotIn(name, files)
                with self.subTest(name=name), patch.dict(delta), self.assertRaises(Mismatch):
                    del delta[name]
                    moved.methods_inventory(files)
                with self.assertRaises(Mismatch):
                    moved.methods_inventory({**files, name: "0"*64})
            else:
                with self.subTest(name=name), self.assertRaises(Mismatch):
                    moved.methods_inventory({key: value for key, value in files.items() if key != name})

    def test_only_six_theory_references_moved(self):
        archive = ROOT / "docs/legacy/p7-public"
        old = trace.table((archive / "detailed-design.md").read_text(encoding="utf8"), "snapshot", 3)
        rows = trace.design(ROOT, require_current=True)
        for key, row in rows.items():
            expected = [s.replace("(../../theory/", "(theory/") for s in old[key]]
            self.assertEqual(row["design"], expected, key)
        links = [k for k, row in rows.items() if "(theory/" in row["design"][0]]
        self.assertEqual(links, ["R38", "R39", "R40", "R41", "R43", "R44"])

    def test_replay_rejects_third_digests_and_cross_version_substitution(self):
        name = "tests/p7/unweighted.py"
        old, new = moved.PAIRS[name][0], moved.DEVELOPMENT[name][1]
        saved = dict(kind="test", digest=old)
        live = dict(baseline=PIN, additions={name:dict(kind="test", digest=new)})
        moved.check_extension(live, name, saved, moved.PREVIOUS, "/history/")
        with self.assertRaises(Mismatch):
            moved.check_extension(live, name, saved, PIN, "/history/")
        live["additions"][name]["digest"] = "0"*64
        with self.assertRaises(Mismatch):
            moved.check_extension(live, name, saved, moved.PREVIOUS, "/history/")

    def test_facility_replay_binds_all_other_fields(self):
        old, new = moved.PAIRS["tests/p7/facility_pair.py"]
        live = dict(baseline=PIN, sources={"facility_pair.py":new}, budget=31)
        saved = dict(baseline=moved.PREVIOUS, sources={"facility_pair.py":old}, budget=31)
        self.assertEqual(moved.replay_scope(live, saved), saved)
        self.assertEqual(moved.replay_scope(live, deepcopy(live)), live)
        for change in (dict(budget=32), dict(sources={}), dict(baseline="unknown")):
            with self.assertRaises(Mismatch):
                moved.replay_scope(live, dict(saved, **change))
        self.assertEqual(live["baseline"], PIN)
