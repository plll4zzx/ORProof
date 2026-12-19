from itertools import product
from random import Random
import unittest

from core.math import Diagnostic
from library.flow import Arc, Network, solve, verify


class FlowTests(unittest.TestCase):
    def test_parallel_edges_and_potential(self):
        net = Network((1, -1), (Arc(0, 1, 0, 1, 2), Arc(0, 1, 0, 1, 5)))
        proof = solve(net)
        self.assertEqual(verify(net, proof)["value"], 2)
        for bad in (dict(flow=[0, 1]), dict(flow=[0, 0]), dict(flow=[True, 0]),
                    dict(potential=[0, 0]), dict(network="other"), dict(value=2)):
            with self.subTest(bad=bad), self.assertRaises(Diagnostic):
                verify(net, {**proof, **bad})

    def test_incoming_lower_bounds(self):
        net = Network((0, 0), (Arc(1, 0, 2, 2, 1), Arc(0, 1, 0, 1, 2)))
        proof = solve(net)
        self.assertEqual(verify(net, proof)["shortage"], 1)
        for cut in ([], [1], [0, 1], [0, 0], [False]):
            with self.assertRaisesRegex(Diagnostic, "E_CUT"):
                verify(net, dict(proof, cut=cut))

    def test_small_graphs(self):
        rng = Random(841)
        statuses = set()
        for _ in range(200):
            supplies = [rng.randint(-3, 3) for _ in range(3)]
            net = Network(tuple([*supplies, -sum(supplies)]), tuple(
                Arc(*rng.sample(range(4), 2), rng.randrange(2), rng.randrange(1, 4),
                    rng.randrange(7)) for _ in range(6)))
            result = verify(net, solve(net))
            statuses.add(result["status"])
            optimum = None
            for flow in product(*(range(a.lower, a.upper + 1) for a in net.arcs)):
                net_out = [0] * 4
                for a, v in zip(net.arcs, flow):
                    net_out[a.tail] += v
                    net_out[a.head] -= v
                if net_out == list(net.supply):
                    cost = sum(x * a.cost for x, a in zip(flow, net.arcs))
                    optimum = cost if optimum is None else min(optimum, cost)
            self.assertEqual(result.get("value"), optimum)
        self.assertEqual(statuses, {"optimal", "infeasible"})
