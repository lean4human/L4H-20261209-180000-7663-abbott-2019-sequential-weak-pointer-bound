import Target

/-! Counterexample with three projections on ℂ^3. P1 projects onto (1, 1, -1), P2 = I - |v⟩⟨v|
with v = (0, 1, -1)/√2, and P3 = I - |w⟩⟨w| with w = (1, 0, -1)/√2. For the state e3 the
pointer mean is (1/4)⟨e3| {P1, {P2, P3}} |e3⟩ = -1/6 < -1/8. The matrices are checked entrywise
to be idempotent and self-adjoint. The example and the proof script are those of
D5/S3/Quantum/Measurement/Weak/SequentialWeakPointerRefutation.lean in
the-omega-institute/trureturing (Apache License 2.0), rewritten for this target's names. -/

open Matrix

/-- The projection onto `(1, 1, -1)`. -/
noncomputable def abbottWitnessP1 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1 / 3, 1 / 3, -1 / 3; 1 / 3, 1 / 3, -1 / 3; -1 / 3, -1 / 3, 1 / 3]

/-- The projection `I - |v⟩⟨v|` with `v = (0, 1, -1)/√2`. -/
noncomputable def abbottWitnessP2 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 1 / 2, 1 / 2; 0, 1 / 2, 1 / 2]

/-- The projection `I - |w⟩⟨w|` with `w = (1, 0, -1)/√2`. -/
noncomputable def abbottWitnessP3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1 / 2, 0, 1 / 2; 0, 1, 0; 1 / 2, 0, 1 / 2]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hA : ∀ i, IsStarProjection (![abbottWitnessP1, abbottWitnessP2, abbottWitnessP3] i) := by
    intro i
    fin_cases i <;> refine ⟨?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [abbottWitnessP1, abbottWitnessP2, abbottWitnessP3, Matrix.mul_apply,
        Matrix.star_apply, Fin.sum_univ_three] <;> ring
  have hψ : star (Pi.single 2 1 : Fin 3 → ℂ) ⬝ᵥ Pi.single 2 1 = 1 := by
    simp [dotProduct, Pi.single_apply]
  have hval : abbottSequentialPointerMean ![abbottWitnessP1, abbottWitnessP2, abbottWitnessP3]
      (Pi.single 2 1) = -1 / 6 := by
    simp [abbottSequentialPointerMean, abbottSequentialNestedAnti, abbottWitnessP1,
      abbottWitnessP2, abbottWitnessP3, Matrix.mulVec, dotProduct, Pi.single_apply]
    norm_num
  have hle := h 3 2 ![abbottWitnessP1, abbottWitnessP2, abbottWitnessP3] hA (Pi.single 2 1) hψ
  rw [hval] at hle
  norm_num at hle
