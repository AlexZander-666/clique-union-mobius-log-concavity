import Cluster.CoreCases
import Cluster.CoreExtend

/-! The initial ratio certificates for every propagating core shape. -/
noncomputable section
namespace ClusterGraphAudit.CoreSeeds
open Polynomial Seeds CoreCases CoreExtend ProductBound

private theorem good_pair {m j : Size} {a b c e : ℤ} (ha : 0 ≤ a) (hb : 0 < b)
    (hc : 0 ≤ c) (he : 0 < e) (hm : Bound a b (eulerian m) (mobiusRow m))
    (hj : Bound c e (eulerian j) (mobiusRow j))
    (hcut : ((m.val : ℤ)+j.val)*(a*c) < 2*(b*e)) : Good [m,j] := by
  refine ⟨a*c,b*e,mul_nonneg ha hc,mul_pos hb he,?_,?_⟩
  · simpa using convolve ha he.le (linearProduct_nonnegative (mobiusRow_positiveLinearProduct m))
      (eulerian_nonnegative j) hm hj
  · have hdeg : ((degreeBound [m,j] : ℤ)+2) = (m.val : ℤ)+j.val := by
      simp [degreeBound, Nat.cast_sub (Nat.succ_le_of_lt m.property),
        Nat.cast_sub (Nat.succ_le_of_lt j.property)]
      ring
    rwa [hdeg]

private theorem bound_mid {m : Size} (hm : 5 ≤ m.val) (hm' : m.val ≤ 6) :
    Bound 1 4 (eulerian m) (mobiusRow m) := by
  intro i
  by_cases h5 : m.val = 5
  · have h : m = five := Subtype.ext h5
    subst m
    simpa using RowBounds.bound_five i
  · have h6 : m.val = 6 := by omega
    have h := RowBounds.bound_large m.val (by omega) i
    have hz := eulerian_nonnegative m i
    simp only [one_mul]
    change (m.val : ℤ)*(eulerian m).coeff i ≤ (mobiusRow m).coeff i at h
    rw [h6] at h
    omega

private theorem good_mid_pair {m j : Size} (hm : 5 ≤ m.val) (hm' : m.val ≤ 6)
    (hj : 3 ≤ j.val) : Good [m,j] := by
  have hrow := bound_mid hm hm'
  by_cases h3 : j.val = 3
  · have heq : j = three := Subtype.ext h3
    subst j
    apply good_pair (by decide) (by decide) (by decide) (by decide) hrow RowBounds.bound_three
    change ((m.val : ℤ)+3)*(1*4) < 2*(4*5)
    omega
  by_cases h4 : j.val = 4
  · have heq : j = four := Subtype.ext h4
    subst j
    apply good_pair (by decide) (by decide) (by decide) (by decide) hrow RowBounds.bound_four
    change ((m.val : ℤ)+4)*(1*3) < 2*(4*7)
    omega
  by_cases h5 : j.val = 5
  · apply good_pair (by decide) (by decide) (by decide) (by decide) hrow (bound_mid (by omega) (by omega))
    omega
  have hbig : Bound 1 (j.val : ℤ) (eulerian j) (mobiusRow j) := by
    intro i
    simpa using RowBounds.bound_large j.val (by omega) i
  apply good_pair (by decide) (by decide) (by decide) (by omega) hrow hbig
  omega

theorem seed_good {s : List Size} (hs : Seed s) : Good s := by
  cases hs with
  | big hm => exact seed_large _ (by omega)
  | midPair hm hm' hj => exact good_mid_pair hm hm' hj
  | fourPair =>
    exact good_pair (by decide) (by decide) (by decide) (by decide)
      RowBounds.bound_four RowBounds.bound_four (by decide)
  | mixed =>
    refine ⟨1,5,by decide,by decide,?_,by decide⟩
    intro i
    simpa [pow_succ, mul_assoc] using Seeds.mixed_seed i
  | triangles =>
    refine ⟨4,25,by decide,by decide,?_,by decide⟩
    intro i
    simpa [pow_succ, mul_assoc] using Seeds.triangles_seed i

theorem seed_degree {s : List Size} (hs : Seed s) : 6 ≤ degreeBound s := by
  cases hs with
  | big hm => simp [degreeBound]; omega
  | midPair hm hm' hj => simp [degreeBound]; omega
  | fourPair | mixed | triangles => decide

#print axioms seed_good
#print axioms seed_degree
end ClusterGraphAudit.CoreSeeds
