import OMAStatements.S_mse_74502

/-!
# The separable case of Mathematics Stack Exchange question 74502

This is a Lean proof of H. W. Martin's theorem on separable spaces with a
zero-set diagonal. It uses the definitions in the Left to Solve statement.
Formalization: @chimestone, with Codex.

Original question: https://math.stackexchange.com/questions/74502
Reference: H. W. Martin, *Contractibility of topological spaces onto metric spaces*.
-/

namespace OMA.S_mse_74502

/-- Evaluate a zero-set witness along a countable dense set. Its rows distinguish
points, so the induced topology from the countable cube is metrizable. -/
theorem submetrizable_of_separable (X : Type) [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] (h : HasZerosetDiagonal X) : Submetrizable X := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense X
  let : Countable s := hs.to_subtype
  let e : X → (s → unitInterval) := fun x z => f (x, z.1)
  have he : Continuous e := continuous_pi fun z =>
    f.continuous.comp (continuous_id.prodMk continuous_const)
  have hinj : Function.Injective e := by
    intro x y hxy
    have hrow : (fun z : X => f (x, z)) = (fun z : X => f (y, z)) :=
      hd.denseRange_val.equalizer
        (f.continuous.comp (continuous_const.prodMk continuous_id))
        (f.continuous.comp (continuous_const.prodMk continuous_id))
        (funext fun z => congrFun hxy z)
    have hyy : (y, y) ∈ Set.diagonal X := rfl
    rw [hf] at hyy
    have hdiag : (x, y) ∈ Set.diagonal X := by
      rw [hf]
      change f (x, y) = 0
      exact (congrFun hrow y).trans hyy
    exact hdiag
  refine ⟨TopologicalSpace.induced e inferInstance, continuous_iff_le_induced.mp he, ?_⟩
  let : TopologicalSpace X := TopologicalSpace.induced e inferInstance
  exact hinj.isEmbedding_induced.metrizableSpace

/-- In the exact target on the desk, nonseparability follows from the other conditions. -/
theorem counterexample_iff :
    (type_of% @OMA.S_mse_74502.main) ↔
      ∃ (X : Type) (_ : TopologicalSpace X), CCC X ∧ HasZerosetDiagonal X ∧ ¬ Submetrizable X := by
  constructor
  · rintro ⟨X, t, hccc, _, hdiag, hnon⟩
    exact ⟨X, t, hccc, hdiag, hnon⟩
  · rintro ⟨X, t, hccc, hdiag, hnon⟩
    refine ⟨X, t, hccc, ?_, hdiag, hnon⟩
    intro hsep
    exact hnon (@submetrizable_of_separable X t hsep hdiag)

end OMA.S_mse_74502
