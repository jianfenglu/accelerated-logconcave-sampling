import ColdStartV13.VisitStackProgramDerivative
import ColdStartV13.VisitStackBudget
import ColdStartV13.VisitStackInverseUniform

namespace ColdStartV13.VisitStackRoutedSmall
open ContinuousLinearMap
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackInverseUniform
open scoped NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem norm_pack_le {n : ℕ} (x : E) (a : Array E n) :
    ‖pack x a‖≤max ‖x‖ ‖a‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ‖(pack x a.1,a.2)‖ ≤ max ‖x‖ ‖(a.1,a.2)‖
    simp only [Prod.norm_def]
    calc
      max ‖pack x a.1‖ ‖a.2‖ ≤ max (max ‖x‖ ‖a.1‖) ‖a.2‖ :=
        max_le_max (ih a.1) le_rfl
      _ = _ := max_assoc ..

omit [NormedSpace ℝ E] in
theorem pack_zero (n : ℕ) : pack (0:E) (0:Array E n)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext ih rfl

theorem center_bound {n : ℕ} (P : Program E n) (h : weightsOk P)
    (x : E) (a : Array E n) :
    ‖Center P (x,a)‖≤(2+2*(n:ℝ))*max ‖x‖ ‖a‖ := by
  rw [center_eq]
  have hc : center P (pack (0:E) (0:Array E n))=0 := by rw [←center_eq]; exact map_zero (Center P)
  rw [pack_zero] at hc
  have hm := (center_affine_price P h).dist_le_mul (pack x a) 0
  rw [hc,dist_zero_right,dist_zero_right] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (norm_pack_le x a) (by positivity))

theorem inputs_bound {n : ℕ} (P : Program E n) (h : weightsOk P)
    (x : E) (a b : Array E n) :
    ‖allReads P (x,a,b)‖≤(2+2*(n:ℝ))*‖(x,a,b)‖ := by
  induction P with
  | root r f =>
    change ‖(x,a)‖≤(2+2*((0:ℕ):ℝ))*‖(x,(a,b))‖
    have hle : ‖(x,a)‖≤‖(x,(a,b))‖ := by
      simp only [Prod.norm_def]
      exact max_le_max le_rfl (le_max_left _ _)
    refine hle.trans ?_
    have hi := mul_le_mul_of_nonneg_right (show (1:ℝ)≤2+2*((0:ℕ):ℝ) by norm_num) (norm_nonneg (x,(a,b)))
    simpa only [one_mul] using hi
  | @block n P r s f ih =>
    obtain ⟨hP,_,_⟩ := h
    let N := ‖(x,a,b)‖
    have h1 : ‖(x,a.1,b.1)‖≤N := by
      simp only [N,Prod.norm_def]
      exact max_le_max le_rfl (max_le_max (le_max_left _ _) (le_max_left _ _))
    have h2 : max ‖x‖ ‖b.1‖≤N := by
      simp only [N,Prod.norm_def]
      exact max_le_max le_rfl ((le_max_left _ _).trans (le_max_right _ _))
    have h3 : ‖a.2‖≤N := by
      simp only [N,Prod.norm_def]
      exact (le_max_right ‖a.1‖ (max ‖a.2.1‖ ‖a.2.2‖)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hN : 0≤N := norm_nonneg _
    have hC : 0≤2+2*(n:ℝ) := by positivity
    have hD : (2+2*(n:ℝ))≤2+2*((n+1:ℕ):ℝ) := by push_cast; linarith
    have hD' : 1≤2+2*((n+1:ℕ):ℝ) := by
      have hnon : (0:ℝ)≤((n+1:ℕ):ℝ) := by positivity
      linarith
    change ‖(allReads P (x,a.1,b.1),(Center P (x,b.1),a.2))‖≤_
    rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
    refine ⟨((ih hP a.1 b.1).trans (mul_le_mul_of_nonneg_left h1 hC)).trans
      (mul_le_mul_of_nonneg_right hD hN), ?_, ?_⟩
    · exact ((center_bound P hP x b.1).trans (mul_le_mul_of_nonneg_left h2 hC)).trans
        (mul_le_mul_of_nonneg_right hD hN)
    · have hDN := mul_le_mul_of_nonneg_right hD' hN
      rw [one_mul] at hDN
      exact h3.trans hDN

theorem routes_norm {n : ℕ} (P : Program E n) (hP : weightsOk P) :
    ‖Lb P‖≤2+2*(n:ℝ) ∧ ‖La P+Lb P‖≤2+2*(n:ℝ) := by
  constructor <;> apply ContinuousLinearMap.opNorm_le_bound _ (by positivity) <;> intro v
  · change ‖allReads P (0,0,v)‖≤_
    have h := inputs_bound P hP 0 0 v
    simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg v)] using h
  · have h := inputs_bound P hP 0 v v
    have he : (La P+Lb P) v=allReads P (0,v,v) := by
      change allReads P (0,v,0)+allReads P (0,0,v) = _
      rw [←map_add]
      simp only [Prod.mk_add_mk,add_zero,zero_add]
    rw [he]
    simpa only [Prod.norm_def,norm_zero,max_self,max_eq_right (norm_nonneg v)] using h

omit [NormedSpace ℝ E] in
theorem correction_lip {n : ℕ} (P : Program E n) {B : NNReal} (h : smallBlocks B P) :
    LipschitzWith B (readCorrection P) := by
  induction P with
  | root r f => exact h
  | @block n P r s f ih =>
    obtain ⟨hP,hf⟩ := h
    change LipschitzWith B (fun z : Reads E n×(E×(E×E)) => (readCorrection P z.1, f z.2-z.2.2))
    simpa only [mul_one,max_self,Function.comp_apply] using
      ((ih hP).comp (LipschitzWith.prod_fst (α:=Reads E n) (β:=E×(E×E)))).prodMk
        (hf.comp (LipschitzWith.prod_snd (α:=Reads E n) (β:=E×(E×E))))

theorem true_coupling_small {n : ℕ} (P : Program E n) {B : NNReal}
    (hw : weightsOk P) (hb : smallBlocks B P) (cap : (B:ℝ)*(2+2*(n:ℝ))≤1/4)
    (z : Reads E n) :
    ‖(fderiv ℝ (readCorrection P) z).comp (Lb P)‖≤1/4 := by
  have h := norm_fderiv_le_of_lipschitz (𝕜:=ℝ) (x₀:=z) (correction_lip P hb)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul h (routes_norm P hw).1 (norm_nonneg _) B.coe_nonneg).trans cap)

#print axioms true_coupling_small
end
end ColdStartV13.VisitStackRoutedSmall
