import Cluster.CoreSeeds
import Cluster.ShortRows

/-! Assembly of the coefficient theorem on every finite list of positive clique sizes. -/
noncomputable section
namespace ClusterGraphAudit
open SmallFactors CoreCases CoreSeeds CoreExtend ShortRows

private theorem extra_good {sizes extra seed : List Size}
    (hsize : ∀ m ∈ sizes, 3 ≤ m.val) (hp : sizes.Perm (extra++seed)) (hs : Seed seed) :
    Good (extra++seed) := by
  apply prepend_list (seed_good hs) (seed_degree hs)
  intro m hm
  exact hsize m (hp.mem_iff.mpr (List.mem_append_left seed hm))

theorem core_supported (sizes : List Size) (hs : ∀ m ∈ sizes, 3 ≤ m.val) :
    SupportedLC (productDifference sizes) (degreeBound sizes) := by
  rcases classify sizes hs with ⟨s,hp,ht⟩ | ⟨extra,seed,hp,hseed⟩
  · rw [productDifference_perm hp, degreeBound_perm hp]
    exact short_supported ht
  · have hg := extra_good hs hp hseed
    rw [productDifference_perm hp, degreeBound_perm hp]
    exact Or.inr ⟨⟨fun _ ↦ hg.positive, fun _ ↦ hg.outside⟩, hg.coefficientLC⟩

/-- For all sizes, in arbitrary order, including the empty list and the zero-difference
cases, the coefficients satisfy the original weak log-concavity inequalities. -/
theorem verifiedProductClaim : ProductClaim := productClaim_of_large core_supported

/-- Strictness and positive support of a nonempty core, except for a single triangle. -/
theorem core_positive_strict {sizes : List Size} (hs : ∀ m ∈ sizes, 3 ≤ m.val)
    (hn : sizes ≠ []) (ht : sizes ≠ [Seeds.three]) :
    PositiveSupport (productDifference sizes) (degreeBound sizes) ∧
    StrictCoefficientLC (productDifference sizes) (degreeBound sizes) := by
  rcases classify sizes hs with ⟨s,hp,hshort⟩ | ⟨extra,seed,hp,hseed⟩
  · rw [productDifference_perm hp, degreeBound_perm hp]
    apply short_positive_strict hshort
    · rintro rfl
      exact hn (by simpa using hp)
    · rintro rfl
      exact ht (by simpa using hp)
  · have hg := extra_good hs hp hseed
    rw [productDifference_perm hp, degreeBound_perm hp]
    exact ⟨⟨fun _ ↦ hg.positive, fun _ ↦ hg.outside⟩, hg.strict⟩

theorem graphTarget_of_identifications {mu h : GraphPolynomial}
    (hb : GraphBridges mu h) : GraphTarget mu h :=
  graphTarget_of_bridges verifiedProductClaim hb

#print axioms graphTarget_of_identifications
#print axioms verifiedProductClaim
#print axioms core_positive_strict
end ClusterGraphAudit
