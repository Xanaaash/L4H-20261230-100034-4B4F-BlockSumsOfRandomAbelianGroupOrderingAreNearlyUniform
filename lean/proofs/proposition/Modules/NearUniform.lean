import Target
import BlockDecay

open Finset
noncomputable section
namespace NearUniform

variable {Ω H : Type} [Fintype Ω] [AddCommGroup H] [Fintype H] [DecidableEq H]

/- Sum all characters and remove the trivial one before taking norms. -/
lemma inversion (v : Ω → H) (t : H) (ε : ℝ) (hp : 0 ≤ ε)
    (h : ∀ χ : AddChar H ℂ, χ ≠ 1 →
      ‖∑ x, χ (v x)‖ ≤ ε * Fintype.card Ω) :
    |(((univ : Finset Ω).filter fun x => v x = t).card : ℝ) * Fintype.card H -
      Fintype.card Ω| ≤ ε * Fintype.card Ω * Fintype.card H := by
  classical
  let F (χ : AddChar H ℂ) := ∑ x, χ (v x - t)
  have e : ∑ χ, F χ =
      (((univ : Finset Ω).filter fun x => v x = t).card : ℂ) * Fintype.card H := by
    unfold F
    rw [sum_comm]
    simp_rw [AddChar.sum_apply_eq_ite,sub_eq_zero]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  have trivial : F 1 = Fintype.card Ω := by simp [F,AddChar.one_apply]
  have rest : ∑ χ ∈ univ.erase 1, F χ =
      (((univ : Finset Ω).filter fun x => v x = t).card : ℂ) * Fintype.card H -
        Fintype.card Ω := by
    rw [← e,← trivial]
    exact eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ 1))
  have est : ‖∑ χ ∈ univ.erase 1, F χ‖ ≤ ε * Fintype.card Ω * Fintype.card H := by
    apply le_trans (norm_sum_le _ _)
    calc
      _ ≤ ∑ _χ ∈ (univ : Finset (AddChar H ℂ)).erase 1, ε * Fintype.card Ω := by
        apply sum_le_sum
        intro χ hχ
        unfold F
        simp_rw [sub_eq_add_neg,AddChar.map_add_eq_mul,← sum_mul,norm_mul,χ.norm_apply,mul_one]
        exact h χ (mem_erase.mp hχ).1
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_comm]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast (card_erase_le ..).trans (by rw [card_univ,AddChar.card_eq])
  rw [rest] at est
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  exact est

variable {J G : Type} [Fintype J] [DecidableEq J] [AddCommGroup G] {R : J}

/- The reservoir coordinate maps identically to zero. -/
def axis (R i : J) : G →+ ({j : J // j ≠ R} → G) where
  toFun x j := if i = j.val then x else 0
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; split <;> simp

def restrict (R : J) (x : J → G) : {j : J // j ≠ R} → G := fun j => x j

lemma decompose (χ : AddChar ({j : J // j ≠ R} → G) ℂ) (x : J → G) :
    χ (restrict R x) = ∏ i, (χ.compAddMonoidHom (axis R i)) (x i) := by
  have e : restrict R x = ∑ i, axis R i (x i) := by
    ext j
    simp [restrict,Finset.sum_apply,axis]
  have aux (s : Finset J) :
      χ (∑ i ∈ s, axis R i (x i)) = ∏ i ∈ s, χ (axis R i (x i)) := by
    induction s using Finset.induction_on with
    | empty => simp [AddChar.map_zero_eq_one]
    | @insert i s hi ih =>
      rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]
  rw [e,aux]
  rfl

omit [Fintype J] in
lemma at_reservoir (χ : AddChar ({j : J // j ≠ R} → G) ℂ) :
    χ.compAddMonoidHom (axis R R) = 1 := by
  apply AddChar.ext
  intro x
  have e : axis R R x = (0 : {j : J // j ≠ R} → G) := by
    ext j
    simp [axis,Ne.symm j.property]
  rw [AddChar.compAddMonoidHom_apply,e,AddChar.map_zero_eq_one,AddChar.one_apply]

lemma some_coord (χ : AddChar ({j : J // j ≠ R} → G) ℂ) (hχ : χ ≠ 1) :
    ∃ i, χ.compAddMonoidHom (axis R i) ≠ 1 := by
  by_contra! h
  apply hχ
  apply AddChar.ext
  intro v
  let x : J → G := fun i => if e : i ≠ R then v ⟨i,e⟩ else 0
  have eq : restrict R x = v := by
    funext j
    simp [restrict,x,j.property]
  have e := decompose χ x
  simpa only [eq,h,AddChar.one_apply,prod_const_one] using e

lemma coordinates {r : ℕ} (a : Fin (r+1)) :
    Fintype.card {j : Fin (r+1) // j ≠ a} = r := by
  rw [Fintype.card_subtype_compl (fun j => j = a)]
  simp

lemma divide {a b c ε : ℝ} (hb : 0 < b) (hc : 0 < c)
    (h : |a*c-b| ≤ ε*b*c) : |a/b - 1/c| ≤ ε := by
  rw [div_sub_div _ _ hb.ne' hc.ne',mul_one,abs_div,abs_of_pos (mul_pos hb hc),
    div_le_iff₀ (mul_pos hb hc),← mul_assoc]
  exact h

end NearUniform
end
