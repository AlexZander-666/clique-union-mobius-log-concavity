import Cluster.UpperContraction

/-! Independent block weights on an ordinary finite partition. -/
noncomputable section
open scoped Classical BigOperators

namespace ClusterGraphAudit.WeightedBond.WeightFibers
open Contraction
variable {V : Type*} [Fintype V]

abbrev Shape (V : Type*) [Fintype V] := Finpartition (Finset.univ : Finset V)
abbrev Labels (S : Shape V) := (B : ↥S.parts) → Fin B.val.card

private def tagged (S : Shape V) (w : Labels S) (B : ↥S.parts) : Block (K V) := by
  refine ⟨(B.val, ⟨(w B).val, (w B).isLt.trans_le ((Finset.card_le_univ _).trans
    (Nat.le_succ _))⟩), (w B).isLt, ?_⟩
  have h := S.nonempty_of_mem_parts B.property
  let : Nonempty (B.val : Set V) := ⟨⟨h.choose, h.choose_spec⟩⟩
  have he : (K V).induce (B.val : Set V) = ⊤ := by
    ext a b
    exact Subtype.val_injective.ne_iff
  rw [he]
  exact SimpleGraph.connected_top

def pack (S : Shape V) (w : Labels S) : OrderedPartition (K V) := by
  refine ⟨⟨Finset.univ.image (tagged S w), ?_⟩⟩
  intro x
  obtain ⟨b, ⟨hb, hxb⟩, hu⟩ := S.existsUnique_mem (Finset.mem_univ x)
  let B : ↥S.parts := ⟨b, hb⟩
  refine ⟨tagged S w B, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hxb⟩, ?_⟩
  rintro z ⟨hz, hxz⟩
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hz
  exact congrArg (tagged S w) (Subtype.ext (hu c.val ⟨c.property, hxz⟩))

def forget (Q : OrderedPartition (K V)) : Shape V := by
  refine Finpartition.ofExistsUnique (Q.partition.val.image Block.vertices)
    (fun _ _ ↦ Finset.subset_univ _) ?_ ?_
  · intro x _
    obtain ⟨a, ⟨ha, hxa⟩, hu⟩ := Q.partition.property x
    refine ⟨a.vertices, ⟨Finset.mem_image_of_mem _ ha, hxa⟩, ?_⟩
    rintro s ⟨hs, hxs⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
    exact congrArg Block.vertices (hu b ⟨hb, hxs⟩)
  · rintro h
    obtain ⟨a, _, he⟩ := Finset.mem_image.mp h
    exact a.nonempty.ne_empty he

theorem forget_pack (S : Shape V) (w : Labels S) : forget (pack S w) = S := by
  apply Finpartition.ext
  ext b
  change b ∈ (Finset.univ.image (tagged S w)).image Block.vertices ↔ b ∈ S.parts
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨B, rfl⟩, rfl⟩
    exact B.property
  · intro hb
    exact ⟨_, ⟨⟨b, hb⟩, rfl⟩, rfl⟩

private theorem sameSupport (Q : OrderedPartition (K V)) {a b : Block (K V)}
    (ha : a ∈ Q.partition.val) (hb : b ∈ Q.partition.val) (h : a.vertices = b.vertices) :
    a = b := by
  obtain ⟨x, hx⟩ := a.nonempty
  exact (Q.partition.property x).unique ⟨ha, hx⟩ ⟨hb, h ▸ hx⟩

private theorem pack_inj (S : Shape V) {w u : Labels S} (h : pack S w = pack S u) : w = u := by
  funext B
  have hm : tagged S w B ∈ (pack S u).partition.val :=
    h ▸ Finset.mem_image_of_mem (tagged S w) (Finset.mem_univ B)
  obtain ⟨C, _, he⟩ := Finset.mem_image.mp hm
  have hCB : C = B := Subtype.ext (congrArg Block.vertices he)
  subst C
  exact Fin.ext (congrArg Block.weight he.symm)

private def old (Q : OrderedPartition (K V)) (B : ↥(forget Q).parts) :=
  (Finset.mem_image.mp B.property).choose

private theorem old_spec (Q : OrderedPartition (K V)) (B : ↥(forget Q).parts) :
    old Q B ∈ Q.partition.val ∧ (old Q B).vertices = B.val :=
  (Finset.mem_image.mp B.property).choose_spec

def oldWeights (Q : OrderedPartition (K V)) : Labels (forget Q) := fun B ↦
  ⟨(old Q B).weight, (old_spec Q B).2 ▸ (old Q B).property.1⟩

private theorem tagged_old (Q : OrderedPartition (K V)) (B : ↥(forget Q).parts) :
    tagged (forget Q) (oldWeights Q) B = old Q B :=
  Subtype.ext (Prod.ext (old_spec Q B).2.symm (Fin.ext rfl))

theorem pack_oldWeights (Q : OrderedPartition (K V)) : pack (forget Q) (oldWeights Q) = Q := by
  apply (orderedPartitionEquiv _).injective
  apply Subtype.ext
  ext a
  change a ∈ Finset.univ.image _ ↔ a ∈ Q.partition.val
  constructor
  · intro h
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp h
    rw [tagged_old]
    exact (old_spec Q B).1
  · intro ha
    let B : ↥(forget Q).parts := ⟨a.vertices, Finset.mem_image_of_mem _ ha⟩
    exact Finset.mem_image.mpr ⟨B, Finset.mem_univ _, (tagged_old Q B).trans
      (sameSupport Q (old_spec Q B).1 ha (old_spec Q B).2)⟩

def packEquiv : (Σ S : Shape V, Labels S) ≃ OrderedPartition (K V) :=
  Equiv.ofBijective (fun p ↦ pack p.1 p.2) ⟨by
    rintro ⟨S, u⟩ ⟨T, v⟩ h
    have hST := (forget_pack S u).symm.trans ((congrArg forget h).trans (forget_pack T v))
    subst T
    exact congrArg (Sigma.mk S) (pack_inj S h), fun Q ↦
      ⟨⟨forget Q, oldWeights Q⟩, pack_oldWeights Q⟩⟩

private theorem tagged_inj (S : Shape V) (w : Labels S) : Function.Injective (tagged S w) :=
  fun _ _ h ↦ Subtype.ext (congrArg Block.vertices h)

theorem count_pack (S : Shape V) (w : Labels S) : (pack S w).partition.val.card = S.parts.card := by
  change (Finset.univ.image (tagged S w)).card = _
  simp [Finset.card_image_of_injective _ (tagged_inj S w)]

theorem total_pack (S : Shape V) (w : Labels S) : totalWeight (pack S w) = ∑ B, (w B).val := by
  unfold totalWeight
  change (∑ a ∈ Finset.univ.image (tagged S w), a.weight) = _
  rw [Finset.sum_image (fun a _ b _ h ↦ tagged_inj S w h)]
  rfl

def bracket (n : ℕ) : Polynomial ℤ := ∑ i : Fin n, Polynomial.X ^ i.val

def shapeWeight (S : Shape V) : Polynomial ℤ := ∏ B ∈ S.parts, bracket B.card

theorem fiber_sum (S : Shape V) :
    (∑ w : Labels S, (Polynomial.X : Polynomial ℤ) ^ totalWeight (pack S w)) = shapeWeight S := by
  rw [shapeWeight, ← Finset.prod_attach, ← Finset.univ_eq_attach]
  simpa only [total_pack, bracket, Finset.prod_pow_eq_pow_sum] using
    (Fintype.prod_sum (fun (B : ↥S.parts) (i : Fin B.val.card) ↦
      (Polynomial.X : Polynomial ℤ) ^ i.val)).symm

theorem sum_by_shape (f : ℕ → Polynomial ℤ) :
    (∑ Q : OrderedPartition (K V), Polynomial.X ^ totalWeight Q * f Q.partition.val.card) =
      ∑ S : Shape V, shapeWeight S * f S.parts.card := by
  let e := packEquiv (V := V)
  rw [← e.sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro S _
  change (∑ w : Labels S, Polynomial.X ^ totalWeight (pack S w) * f (pack S w).partition.val.card) = _
  simp only [count_pack, ← Finset.sum_mul, fiber_sum]

end ClusterGraphAudit.WeightedBond.WeightFibers
