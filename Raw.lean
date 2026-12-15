import Main

universe u
open Filter
open scoped Topology

/-- A stand-alone statement, written without any of the project definitions. -/
noncomputable def independentNormalizedMean (G : Type u) [Fintype G] [AddCommGroup G] : ℝ := by
  classical
  letI : Fintype (Fin (Fintype.card G) ≃ G) := Fintype.ofFinite _
  exact (∑ π : Fin (Fintype.card G) ≃ G,
    (((Finset.univ : Finset (Fin (Fintype.card G))).image fun j =>
      ((List.ofFn fun i => π i).take (j.val + 1)).sum).card : ℝ)) /
      Fintype.card (Fin (Fintype.card G) ≃ G) / Fintype.card G

theorem independentResult :
    ∀ (A : ℕ → Type u) [∀ i, Fintype (A i)] [∀ i, AddCommGroup (A i)],
    Tendsto (fun i => Fintype.card (A i)) atTop atTop →
    Tendsto (fun i => independentNormalizedMean (A i)) atTop (𝓝 (1 - Real.exp (-1))) := by
  intro A _ _ h
  exact LevSpec.lev A h

#print axioms independentResult
