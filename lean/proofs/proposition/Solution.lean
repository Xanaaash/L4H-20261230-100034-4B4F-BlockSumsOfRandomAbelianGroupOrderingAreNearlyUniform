import Target
import BlockDecay
import NearUniform

open NearUniform BlockDecay

/- Weiming Kong, Lemma 1, inequality (2). Fourier inversion on the tuple
   excluding the reservoir, followed by the paired block estimate. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro G _ _ _ r B R u _ _ hn m hm hm'
  let I := Fin (Fintype.card G)
  let J := Fin (r+1)
  let X (σ : I ≃ G) (i : J) := ∑ j, if B j = i then σ j else 0
  let v (σ : I ≃ G) := NearUniform.restrict R (X σ)
  let t := NearUniform.restrict R u
  have h (χ : AddChar ({j : J // j ≠ R} → G) ℂ) (hχ : χ ≠ 1) :
      ‖∑ σ : I ≃ G, χ (v σ)‖ ≤ (3/4 : ℝ)^m * Fintype.card (I ≃ G) := by
    let c := fun i => χ.compAddMonoidHom (axis R i)
    obtain ⟨i,hi⟩ := some_coord χ hχ
    have hs : 3 * ((Finset.univ : Finset I)ᶜ.card + 2*m) + 2*m ≤
        (Finset.univ : Finset I).card := by
      simp [I]
      omega
    have e := decay B c i R hi (at_reservoir χ) m (W := fun _ => 1)
      (by intro _ _ _ _ _; rfl) hs hm
    have f (σ : I ≃ G) : χ (v σ) = ∏ j, c (B j) (σ j) :=
      (decompose χ (X σ)).trans (grouped B c σ)
    simp_rw [f]
    simpa only [total,one_mul,norm_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      mul_one] using e
  have q := inversion v t _ (by positivity : (0:ℝ) ≤ (3/4)^m) h
  have card : Fintype.card (I ≃ G) = (Fintype.card G).factorial := by
    rw [Fintype.card_equiv (Fintype.equivFin G).symm]
    simp
  have eq (σ : I ≃ G) : v σ = t ↔ ∀ i, i ≠ R → X σ i = u i :=
    ⟨fun e i hi => congrFun e ⟨i,hi⟩, fun e => funext fun i => e i i.property⟩
  simp only [eq,card,Fintype.card_fun,coordinates,Nat.cast_pow] at q
  exact divide (by positivity) (by positivity) q
