import Statement

/-! Decomposition of finite graphs all of whose connected components are cliques. -/

noncomputable section

namespace ClusterGraphAudit

private theorem vertex_card (s : List Size) : Nat.card (Vertex s) = (s.map Subtype.val).sum := by
  rw [← List.ofFn_getElem_eq_map s Subtype.val, List.sum_ofFn]
  simp [Vertex]

private theorem degree_add_length (s : List Size) :
    degreeBound s + s.length = (s.map Subtype.val).sum := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp [degreeBound] at ih ⊢
    have := a.property
    omega

/-- A simultaneous clique-union isomorphism and identification of the degree
bound. The construction also applies to the empty vertex type. -/
theorem exists_clique_decomposition {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCluster G) :
    ∃ s : List Size, Nonempty (G ≃g unionOfCliques s) ∧ n - componentCount G = degreeBound s := by
  classical
  let _ := Fintype.ofFinite G.ConnectedComponent
  let label := Fintype.equivFin G.ConnectedComponent
  let order (c : G.ConnectedComponent) : Size :=
    ⟨Nat.card c.supp, Nat.card_pos_iff.mpr ⟨c.nonempty_supp.to_subtype, inferInstance⟩⟩
  let s := List.ofFn fun i ↦ order (label.symm i)
  let base : G.ConnectedComponent ≃ Fin s.length := label.trans (finCongr (by simp [s]))
  have fiber_card (c : G.ConnectedComponent) : (s.get (base c)).val = Nat.card c.supp := by
    dsimp only [s]
    rw [List.get_ofFn]
    change (order (label.symm (label c))).val = _
    rw [label.symm_apply_apply]
  let fiber (c : G.ConnectedComponent) : c.supp ≃ Fin (s.get (base c)).val := by
    letI := Fintype.ofFinite c.supp
    exact Fintype.equivFinOfCardEq (α := c.supp) ((Nat.card_eq_fintype_card.symm).trans (fiber_card c).symm)
  let e : Fin n ≃ Vertex s :=
    (Equiv.sigmaFiberEquiv G.connectedComponentMk).symm.trans (Equiv.sigmaCongr base fiber)
  have first (x : Fin n) : (e x).1 = base (G.connectedComponentMk x) := rfl
  refine ⟨s, ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩, ?_⟩
  · intro x y
    change ((e x).1 = (e y).1 ∧ e x ≠ e y) ↔ G.Adj x y
    rw [first, first, base.injective.eq_iff, e.injective.ne_iff]
    exact ⟨fun h ↦ hG x y h.2 (SimpleGraph.ConnectedComponent.exact h.1),
      fun h ↦ ⟨SimpleGraph.ConnectedComponent.sound h.reachable, h.ne⟩⟩
  · have hn := Nat.card_congr e
    rw [Nat.card_fin, vertex_card] at hn
    have hc : s.length = componentCount G := by simp [s, componentCount, Nat.card_eq_fintype_card]
    have hd := degree_add_length s
    omega

end ClusterGraphAudit
