import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarUnitJets
import ColdStartV13.VisitGainTimeSideLogRead
import ColdStartV13.V0808GainPhysicalSplit
import ColdStartV13.VisitTerminalRawSignedGaussianProduct

/-! Restricting the actual beta-one unit Haar density to the erased
array gives the all-order relative jet input for the original spare
read and the Gaussian-shear window. -/
namespace ColdStartV13.V0808GainStarUnitSlice
open Set Real MeasureTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity VisitNativeTraceRead
open VisitNativeBracketNormalization (fibreMap fibreLinear fibreMap_derivative)
open V0808GainPhysicalSplitReference (atom_norm_sq orthogonal)
open ComparisonPhysicalDraws (readBlock)
open VisitTerminalSignedNativeNumerator (Relative)
open VisitTerminalObservedSignedPayload (pull)
open VisitTerminalObservedImpulseEnvelope (gaussian)
open VisitFiniteGaussianProjection (TameRatio)
open VisitComplementDensity (pairDensity)
open scoped ContDiff ENNReal
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n
local notation "Y" => X×X

private theorem fibre_form (j : Fin n) (a : A) (z : Y) :
    fibreMap j a z=(fibreLinear j) z+((0:X),a) := by
  apply Prod.ext
  · rfl
  · change a+(atom j z.2).2=(atom j z.2).2+a
    exact add_comm _ _

private theorem fibreLinear_norm (j : Fin n) : ‖(fibreLinear j : Y→L[ℝ]S)‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  have hA : ‖(atom j z.2).2‖=‖z.2‖ := by
    nlinarith only [atom_norm_sq j z.2,norm_nonneg ((atom j z.2).2),norm_nonneg z.2]
  change max ‖z.1‖ ‖(atom j z.2).2‖≤1*max ‖z.1‖ ‖z.2‖
  rw [hA,one_mul]

private theorem fibre_square (j : Fin n) (a : A) (ha : readBlock j a=0) (z : Y) :
    ‖z‖^2≤‖fibreMap j a z‖^2 ∧ ‖fibreMap j a z‖^2≤‖a‖^2+‖z‖^2 := by
  have hf : fibreMap j a z=(z.1,a+(atom j z.2).2) := by
    unfold fibreMap VisitSideGaussianReference.rejoin VisitRetainedGaussianSplit.filled
    apply Prod.ext
    · change z.1+0=z.1
      exact add_zero _
    · rfl
  rw [hf]
  change (max ‖z.1‖ ‖z.2‖)^2≤(max ‖z.1‖ ‖a+(atom j z.2).2‖)^2 ∧
    (max ‖z.1‖ ‖a+(atom j z.2).2‖)^2≤‖a‖^2+(max ‖z.1‖ ‖z.2‖)^2
  have hNorm := orthogonal j a ha z.2
  have h₀ : (max ‖z.1‖ ‖z.2‖)^2=max (‖z.1‖^2) (‖z.2‖^2) := by
    rcases le_total ‖z.1‖ ‖z.2‖ with h|h
    · rw [max_eq_right h,max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 2)]
    · rw [max_eq_left h,max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]
  have h₁ : (max ‖z.1‖ ‖a+(atom j z.2).2‖)^2=
      max (‖z.1‖^2) (‖a+(atom j z.2).2‖^2) := by
    rcases le_total ‖z.1‖ ‖a+(atom j z.2).2‖ with h|h
    · rw [max_eq_right h,max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 2)]
    · rw [max_eq_left h,max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]
  rw [h₀,h₁,hNorm]
  exact ⟨max_le_max le_rfl (le_add_of_nonneg_left (sq_nonneg _)),
    max_le ((le_max_left _ _).trans (le_add_of_nonneg_left (sq_nonneg _)))
      (add_le_add (le_rfl : ‖a‖^2≤‖a‖^2) (le_max_right _ _))⟩

theorem slice (j : Fin n) (a : A) (ha : readBlock j a=0)
    (f : S→ℝ) (hF : ContDiff ℝ ω f) (hT : TameRatio f 1) (hR : Relative f f) :
    let p := f ∘ fibreMap j a
    ContDiff ℝ ω p ∧ TameRatio p 1 ∧ Relative p p := by
  intro p
  obtain ⟨hC,C,L,c,b,D,hC₀,hL,hc,hb,hD,hUp,hLo,hGrad⟩ := hT
  let A₀ : Y→L[ℝ]S := fibreLinear j
  let b₀ : S := (0,a)
  let T := fun y : S=>y+b₀
  have he : fibreMap j a=T ∘ A₀ := funext (fibre_form j a)
  have hT₀ : ContDiff ℝ ω T := contDiff_id.add contDiff_const
  have hpC : ContDiff ℝ ω p := by
    change ContDiff ℝ ω (f ∘ fibreMap j a)
    rw [he]
    exact hF.comp (hT₀.comp A₀.contDiff)
  have hPos (z : S) : 0<f z := (mul_pos hL (exp_pos _)).trans_le (hLo z)
  have hA₀ : ‖A₀‖≤1 := fibreLinear_norm j
  have hN (y : Y) : 1+‖fibreMap j a y‖≤(1+‖a‖)*(1+‖y‖) := by
    have hh := (norm_add_le (A₀ y) b₀).trans
      (add_le_add (((A₀.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) hA₀))) (le_refl _))
    have h₀ : ‖b₀‖=‖a‖ := by simp [b₀,Prod.norm_def]
    rw [h₀] at hh
    change ‖fibreLinear j y+((0:X),a)‖≤‖y‖+‖a‖ at hh
    rw [←fibre_form] at hh
    nlinarith only [hh,mul_nonneg (norm_nonneg a) (norm_nonneg y)]
  have hT' : TameRatio p 1 := by
    refine ⟨hpC.of_le (by simp),C,L*exp (-b*‖a‖^2),c,b,D*(1+‖a‖),
      hC₀,mul_pos hL (exp_pos _),hc,hb,by positivity,?_,?_,?_⟩
    · intro y
      refine (hUp _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC₀.le)
      exact mul_le_mul_of_nonpos_left (fibre_square j a ha y).1 (neg_nonpos.mpr hc.le)
    · intro y
      rw [mul_assoc,←exp_add]
      refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hL.le) (hLo _)
      nlinarith only [mul_le_mul_of_nonneg_left (fibre_square j a ha y).2 hb.le]
    · intro y
      have hF₁ := ((hC.differentiable_one (fibreMap j a y)).hasFDerivAt.comp y
        (fibreMap_derivative j a y)).fderiv
      change ‖fderiv ℝ p y‖≤_
      rw [show fderiv ℝ p y=(fderiv ℝ f (fibreMap j a y)).comp A₀ from hF₁,pow_one]
      exact ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hA₀)).trans
        ((hGrad _).trans (by
          rw [pow_one]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hN y) hD) (hPos _).le).trans_eq (by
            (simp only [p,Function.comp_apply]; ring))))
  have hShift : Relative (f ∘ T) (f ∘ T) := by
    intro m
    obtain ⟨P,hP,k,H⟩ := hR m
    let b := 1+‖b₀‖
    refine ⟨P*b^k,by dsimp [b];positivity,k,?_⟩
    intro y
    change ‖iteratedFDeriv ℝ m (fun y=>f (y+b₀)) y‖≤_
    rw [iteratedFDeriv_comp_add_right]
    have hN' : 1+‖T y‖≤b*(1+‖y‖) := by
      dsimp only [T,b]
      nlinarith only [norm_add_le y b₀,mul_nonneg (norm_nonneg b₀) (norm_nonneg y)]
    exact (H (T y)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN' k) hP)
        (hPos _).le).trans_eq (by (simp only [Function.comp_apply,mul_pow]; ring)))
  have hP' : Relative p p := by
    change Relative (f ∘ fibreMap j a) (f ∘ fibreMap j a)
    rw [he]
    change Relative ((f ∘ T) ∘ A₀) ((f ∘ T) ∘ A₀)
    exact pull ((hF.comp hT₀).of_le (by simp)) hShift (fun y=>(hPos (T y)).le) A₀
  exact ⟨hpC,hT',hP'⟩

/-- Original unit slice times its independent standard Gaussian, as
required by the actual absolute-gain shear. -/
theorem Gaussian_input (j : Fin n) (a : A) (ha : readBlock j a=0)
    (f : S→ℝ) (hF : ContDiff ℝ ω f) (hT : TameRatio f 1) (hR : Relative f f) :
    let p := pairDensity (E:=X) (f ∘ fibreMap j a)
    TameRatio p 1 ∧ ContDiff ℝ ∞ p ∧ Relative p p := by
  intro p
  obtain ⟨hP,hP₁,hPR⟩ := slice j a ha f hF hT hR
  have hPos (z : Y) : 0<f (fibreMap j a z) := by
    obtain ⟨_,_,B,_,b,_,_,hB,_,_,_,_,hLo,_⟩ := hT
    exact (mul_pos hB (exp_pos _)).trans_le (hLo _)
  obtain ⟨hS,_,hRel,_⟩ := VisitTerminalRawSignedGaussianProduct.actual (G:=X)
    (f ∘ fibreMap j a) hP hPos hPR (f ∘ fibreMap j a) (hP.of_le (by simp)) hPR
  exact ⟨gaussian _ hP₁,hS.of_le (by simp),hRel⟩

end
end ColdStartV13.V0808GainStarUnitSlice
#assert_standard_axioms ColdStartV13.V0808GainStarUnitSlice.slice
#assert_standard_axioms ColdStartV13.V0808GainStarUnitSlice.Gaussian_input
#print axioms ColdStartV13.V0808GainStarUnitSlice.Gaussian_input
