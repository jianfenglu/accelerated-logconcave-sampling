import ColdStartV13.VisitEdropInitialCompactTape
import ColdStartV13.VisitCoefficientInitialMaterial

namespace ColdStartV13.VisitEdropInitialCompactGrowth
open Set Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientInitialMaterial ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitImpulseCompactPhysicalCoeff ColdStartV13.VisitImpulseTreeRestriction
open ColdStartV13.VisitEdropInitialCompactTape ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.RelativeDeBruijn
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open private dotRead dotRead_eq from ColdStartV13.VisitEdropInitialCompactTape
open scoped RealInnerProductSpace
noncomputable section
variable {p h d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total p (h+1)+1) d

/-- Uniform linear growth of the literal compact root tape, on the
entire physical sampled length and precision range. -/
theorem draw_root (hp : 1≤p) {s w : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hw : 10≤w)
    (v : (X×X)×Y) :
    ‖(draw (p:=p) (h:=h) ((s,w),v)).1‖≤4*‖v‖ := by
  let β := precisionGain w
  let a := retained p (h+1) (ones (p:=p) (h:=h)) s
  let e := full β a
  let A : X→L[ℝ]Y := axis β e
  let c := e 0/β
  let V := β • v.1.1+Real.sqrt (1-β^2) • v.1.2
  have hb : 0<β := (precisionGain_bounds hw).1
  have hb₂ : (10/11:ℝ)≤β^2 := (precisionGain_bounds hw).2.1
  have hb₃ : β^2≤1 := (precisionGain_bounds hw).2.2
  have hβ : β≤1 := (sq_le_sq₀ hb.le zero_le_one).mp (by simpa only [one_pow] using hb₃)
  have hσ : Real.sqrt (1-β^2)≤1 := Real.sqrt_le_one.2 (by nlinarith only [sq_nonneg β])
  have hsProd : 0≤((1/16:ℝ)-s)*((1/16:ℝ)+s) :=
    mul_nonneg (sub_nonneg.mpr hs.2) (add_nonneg (by norm_num) hs.1)
  have hsSmall : s^2*2≤(1/128:ℝ) := by nlinarith only [hsProd]
  have hMass : mass a≤β^2 :=
    (retained_mass hp _ _).trans (hsSmall.trans (((by norm_num : (1:ℝ)/128≤10/11)).trans hb₂))
  have hunit : (∑ j,e j^2)=β^2 := fixed_norm _ _ hMass
  have hA : A.adjoint.comp A=ContinuousLinearMap.id ℝ X := axis_unit hb e hunit
  have hAn : ‖A‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    have hAz : A.adjoint (A z)=z := DFunLike.congr_fun hA z
    have hEq : ‖A z‖^2=‖z‖^2 := by
      rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,←A.adjoint_inner_right,hAz]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hEq.le
  have hAt : ‖A.adjoint‖≤1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact hAn
  have hD : ‖A.adjoint v.2‖≤‖v‖ :=
    (A.adjoint.le_opNorm v.2).trans
      ((mul_le_mul_of_nonneg_right hAt (norm_nonneg _)).trans (by simpa using norm_snd_le v))
  have hR : ‖readBlock (0:Fin (Total p (h+1)+1)) v.2‖≤‖v‖ :=
    ((readBlock _).le_opNorm v.2).trans
      ((mul_le_mul_of_nonneg_right (read_norm _) (norm_nonneg _)).trans (by simpa using norm_snd_le v))
  have hC : |c|≤1 := by
    have h₀ : e 0^2≤∑ j,e j^2 :=
      Finset.single_le_sum (fun j _=>sq_nonneg (e j)) (Finset.mem_univ 0)
    rw [hunit] at h₀
    have ha : |e 0|≤β := (sq_le_sq₀ (abs_nonneg _) hb.le).mp (by simpa only [sq_abs] using h₀)
    change |e 0/β|≤1
    rw [abs_div,abs_of_pos hb,div_le_one hb]
    exact ha
  have hV : ‖V‖≤2*‖v‖ := by
    have h₁ : ‖v.1.1‖≤‖v‖ := (norm_fst_le v.1).trans (norm_fst_le v)
    have h₂ : ‖v.1.2‖≤‖v‖ := (norm_snd_le v.1).trans (norm_fst_le v)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hb.le,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have q₁ := (mul_le_mul_of_nonneg_right hβ (norm_nonneg v.1.1)).trans (by simpa using h₁)
    have q₂ := (mul_le_mul_of_nonneg_right hσ (norm_nonneg v.1.2)).trans (by simpa using h₂)
    nlinarith only [q₁,q₂]
  change ‖readBlock 0 v.2+c • (V-dotRead β e v.2)‖≤_
  rw [dotRead_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have h := (mul_le_mul_of_nonneg_right hC (norm_nonneg (V-A.adjoint v.2))).trans_eq (one_mul _)
  have h' := h.trans (norm_sub_le V (A.adjoint v.2))
  nlinarith only [hR,h',hV,hD]

end
end ColdStartV13.VisitEdropInitialCompactGrowth
#print axioms ColdStartV13.VisitEdropInitialCompactGrowth.draw_root
