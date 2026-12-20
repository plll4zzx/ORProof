import ORProof.Gap
import ORProof.FixedMap

namespace ORProof.Gap
open Semantics FixedMap

/-- An exact reformulation of a restricted problem. The recovered decision is
    feasible only for that restriction. Its cost is in the original units. -/
theorem recovered (t q : Task) (p : Plan) (y x : Point) (v l : Int)
    (ht : valid t = true) (pos : 0 < p.scale)
    (fw : forwardOK t q p = true) (bw : backOK t q p = true)
    (best : Claim q y v) (decode : image p.decode y = x)
    (price : cost t x = l) : Claim t x l := by
  have lo := FixedMap.lift t q p pos (projection _ _ _ fw) y v best
  have result := conclude t q p ht (recovery _ _ _ bw) y v best lo
  rw [decode, price] at result
  exact result

end ORProof.Gap
