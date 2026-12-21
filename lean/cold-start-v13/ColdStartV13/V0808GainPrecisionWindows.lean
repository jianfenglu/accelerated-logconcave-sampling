import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitActualWeightedPrecision
import Mathlib.MeasureTheory.Function.L2Space

/-! The original shifted precision-window estimate, independent of
construction of the native geometric/mixed integrands. Its only
nonnegative product estimate is ordinary Cauchy--Schwarz on the same
bracket measure, not the wide hard-correction or observation chain. -/
namespace ColdStartV13.V0808GainPrecisionWindows
open MeasureTheory Set Real Filter ProbabilityTheory
open ColdStartV13.VisitActualWeightedPrecision ColdStartV13.VisitPrecisionAverage
open ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section

private theorem sqrt_product {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (F G : A→ℝ) (mF : Measurable F) (mG : Measurable G)
    (nF : ∀x,0≤F x) (nG : ∀x,0≤G x) (iF : Integrable F μ) (iG : Integrable G μ) :
    Integrable (fun x=>√(F x)*√(G x)) μ ∧
      (∫x,√(F x)*√(G x) ∂μ)≤√(∫x,F x ∂μ)*√(∫x,G x ∂μ) := by
  let U := fun x=>√(F x)
  let V := fun x=>√(G x)
  have hU (x : A) : 0≤U x := Real.sqrt_nonneg _
  have hV (x : A) : 0≤V x := Real.sqrt_nonneg _
  have huSq (x : A) : (U x)^2=F x := Real.sq_sqrt (nF x)
  have hvSq (x : A) : (V x)^2=G x := Real.sq_sqrt (nG x)
  have mU : Measurable U := mF.sqrt
  have mV : Measurable V := mG.sqrt
  have huEq : (fun x : A=>(U x)^2)=F := funext huSq
  have hvEq : (fun x : A=>(V x)^2)=G := funext hvSq
  have iuSq : Integrable (fun x : A=>(U x)^2) μ := huEq.symm ▸ iF
  have ivSq : Integrable (fun x : A=>(V x)^2) μ := hvEq.symm ▸ iG
  have iU : MemLp U 2 μ :=
    (memLp_two_iff_integrable_sq mU.aestronglyMeasurable).2 iuSq
  have iV : MemLp V 2 μ :=
    (memLp_two_iff_integrable_sq mV.aestronglyMeasurable).2 ivSq
  have hpq : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) hpq (ae_of_all _ hU) (ae_of_all _ hV)
    (by simpa using iU) (by simpa using iV)
  exact ⟨iU.integrable_mul iV,by
    simpa only [Real.rpow_two,huSq,hvSq,←Real.sqrt_eq_rpow] using hCS⟩

/-- Two-term Cauchy–Schwarz keeps the two terminal losses separate rather than
replacing one of the source second moments by an unrelated constant. -/
theorem combine_sqrt {A B C D : ℝ} (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) (hD : 0≤D) :
    √A*√B+√C*√D ≤ √(A+C)*√(B+D) := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  rw [add_sq,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB,Real.sq_sqrt hC,Real.sq_sqrt hD,
    Real.sq_sqrt (add_nonneg hA hC),Real.sq_sqrt (add_nonneg hB hD)]
  have hh := sq_nonneg (√A*√D-√B*√C)
  rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB,Real.sq_sqrt hC,Real.sq_sqrt hD] at hh
  nlinarith only [hh]

set_option maxHeartbeats 450000 in
theorem shifted_mixed_bracket (Q F G : ℝ→ℝ) (hq : Measurable Q) (hf : Measurable F) (hg : Measurable G)
    (hq0 : ∀p,0≤Q p) (hf0 : ∀p,0≤F p) (hg0 : ∀p,0≤G p)
    (L : ℕ) (hL : 1≤L) {C BF BG : ℝ} (hC : 0≤C) (hBF : 0≤BF) (hBG : 0≤BG)
    (hFI : Integrable F (bracketMeasure L)) (hGI : Integrable G (bracketMeasure L))
    (hwin : ∀j : ℕ, j<100*L → ∀v∈Icc (10+(j:ℝ)+2) (10+(j:ℝ)+3),
      IntegrableOn Q (Icc (10+(j:ℝ)) (10+(j:ℝ)+1)) ∧
      (∫ p in Icc (10+(j:ℝ)) (10+(j:ℝ)+1), Q p) ≤ C*√(F v)*√(G v))
    (hend : ∀v∈Ioc (endPoint L) (endPoint L+2), F v≤BF ∧ G v≤BG) :
    let ρ := bracketMeasure L
    let δ := 2*exp (1-100*(L:ℝ))
    Integrable Q ρ ∧ (∫p,Q p ∂ρ) ≤ C*exp 3*√((∫p,F p ∂ρ)+δ*BF)*√((∫p,G p ∂ρ)+δ*BG) := by
  intro ρ δ
  let K := fun p => √(F p)*√(G p)
  have hkm : Measurable K := hf.sqrt.mul hg.sqrt
  have hk0 (p : ℝ) : 0≤K p := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  obtain ⟨hKI,hKPrice⟩ := sqrt_product ρ F G hf hg hf0 hg0 hFI hGI
  let W := fun p => ENNReal.ofReal (Q p)
  let U := fun p => ENNReal.ofReal (K p)
  have hwin' (j : ℕ) (hj : j<100*L) (v : ℝ) (hv : v∈Ioc (10+(j:ℝ)+2) (10+(j:ℝ)+3)) :
      (∫⁻p in Ioc (10+(j:ℝ)) (10+(j:ℝ)+1), W p)≤ENNReal.ofReal C*U v := by
    obtain ⟨hi,hp⟩ := hwin j hj v ⟨hv.1.le,hv.2⟩
    rw [restrict_Ioc_eq_restrict_Icc]
    change (∫⁻p in Icc _ _, ENNReal.ofReal (Q p)) ≤ ENNReal.ofReal C*ENNReal.ofReal (K v)
    rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hq0),←ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (hp.trans_eq (mul_assoc _ _ _))
  have hb := shifted_precision_bracket_price W U hq.ennreal_ofReal hkm.ennreal_ofReal L hL
    (ENNReal.ofReal C) (ENNReal.ofReal (√BF*√BG)) hwin' (fun v hv => ENNReal.ofReal_le_ofReal
      (mul_le_mul (Real.sqrt_le_sqrt (hend v hv).1) (Real.sqrt_le_sqrt (hend v hv).2) (sqrt_nonneg _) (sqrt_nonneg _)))
  change (∫⁻p,ENNReal.ofReal (Q p) ∂ρ) ≤ ENNReal.ofReal C * ENNReal.ofReal (exp 3) *
    ((∫⁻p,ENNReal.ofReal (K p) ∂ρ)+ENNReal.ofReal δ * ENNReal.ofReal (√BF*√BG)) at hb
  have hd : 0≤δ := by dsimp [δ]; positivity
  have hKi : 0≤∫p,K p ∂ρ := integral_nonneg hk0
  rw [←ofReal_integral_eq_lintegral_ofReal hKI (ae_of_all _ hk0),←ENNReal.ofReal_mul hC,
    ←ENNReal.ofReal_mul hd,←ENNReal.ofReal_add hKi (by positivity),←ENNReal.ofReal_mul (by positivity)] at hb
  have hQI : Integrable Q ρ :=
    ⟨hq.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hq0)).2 (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hQI (ae_of_all _ hq0)] at hb
  have hb' := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤(C*exp 3)*((∫p,K p ∂ρ)+δ*(√BF*√BG)))).mp hb
  have hF0 : 0≤∫p,F p ∂ρ := integral_nonneg fun p => hf0 p
  have hG0 : 0≤∫p,G p ∂ρ := integral_nonneg fun p => hg0 p
  have hroot : δ*(√BF*√BG) = √(δ*BF)*√(δ*BG) := by
    rw [Real.sqrt_mul hd,Real.sqrt_mul hd]
    calc
      δ*(√BF*√BG) = (√δ*√δ)*(√BF*√BG) := by rw [Real.mul_self_sqrt hd]
      _ = _ := by ring
  refine ⟨hQI,hb'.trans ?_⟩
  rw [hroot,mul_assoc (C*exp 3)]
  have hcc := combine_sqrt (A:=∫p,F p ∂ρ) (B:=∫p,G p ∂ρ) (C:=δ*BF) (D:=δ*BG)
    hF0 hG0 (mul_nonneg hd hBF) (mul_nonneg hd hBG)
  exact mul_le_mul_of_nonneg_left ((add_le_add hKPrice (le_refl _)).trans hcc) (by positivity)

theorem bracket_probability {L : ℝ} (hL : 1≤L) : IsProbabilityMeasure (bracketMeasure L) := by
  let P := endPoint L
  have hP : 10≤P := by dsimp [P,endPoint]; linarith
  have hN := normalization_pos hL
  let f := fun p : ℝ => exp (-p)/normalization L
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hi : IntegrableOn f (Ioc 10 P) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hP).mp (hf.intervalIntegrable 10 P)
  constructor
  rw [bracketMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  change (∫⁻p in Ioc 10 P, ENNReal.ofReal (f p))=1
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun p => div_nonneg (exp_nonneg _) hN.le))]
  rw [←intervalIntegral.integral_of_le hP]
  unfold f
  rw [intervalIntegral.integral_div,show (∫p in (10:ℝ)..P, exp (-p))=normalization L from rfl,div_self hN.ne',ENNReal.ofReal_one]

theorem shifted_loss {L S B : ℝ} (hL : 1≤L) (hS : 0≤S)
    (hB : B≤(2:ℝ)^(20*L)*S) :
    (2*exp (1-100*L))*B ≤ (2:ℝ)^(-4*L)*S := by
  refine (mul_le_mul_of_nonneg_left hB (by positivity)).trans ?_
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hS
  have h2 : (2:ℝ)≤exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hlog : log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ (exp 1*exp (1-100*L))*exp (log 2*(20*L)) := by gcongr
    _ = exp (1+(1-100*L)+log 2*(20*L)) := by rw [exp_add,exp_add]
    _ ≤ _ := by apply exp_le_exp.mpr; nlinarith [mul_le_mul_of_nonneg_right hlog (by linarith : 0≤L)]

/- The manuscript choice ε₀=2^-L absorbs the terminal p∈(p★,p★+2]
loss at both square roots. The constant factor 2 is absolute. -/
set_option maxHeartbeats 450000 in
theorem multest (Q F G : ℝ→ℝ) (hq : Measurable Q) (hf : Measurable F) (hg : Measurable G)
    (hq0 : ∀p,0≤Q p) (hf0 : ∀p,0≤F p) (hg0 : ∀p,0≤G p)
    (L : ℕ) (hL : 1≤L) {C S : ℝ} (hC : 0≤C) (hS : 1≤S)
    (hFI : Integrable F (bracketMeasure L)) (hGI : Integrable G (bracketMeasure L)) :
    let ε := (2:ℝ)^(-4*(L:ℝ))
    let iStar := ε*S
    let P := endPoint L
    (∀j : ℕ, j<100*L → ∀v∈Icc (10+(j:ℝ)+2) (10+(j:ℝ)+3),
      IntegrableOn Q (Icc (10+(j:ℝ)) (10+(j:ℝ)+1)) ∧
      (∫ p in Icc (10+(j:ℝ)) (10+(j:ℝ)+1), Q p) ≤ C*√(F v)*√(G v+ε)) →
    (∀v∈Ioc P (P+2), F v≤(2:ℝ)^(20*(L:ℝ))*S ∧ G v+ε≤(2:ℝ)^(20*(L:ℝ))*S) →
    Integrable Q (bracketMeasure L) ∧ (∫p,Q p ∂bracketMeasure L) ≤
      (2*C*exp 3)*√((∫p,F p ∂bracketMeasure L)+iStar)*√((∫p,G p ∂bracketMeasure L)+iStar) := by
  intro ε iStar P hW hEnd
  have hLR : 1≤(L:ℝ) := by exact_mod_cast hL
  have : IsProbabilityMeasure (bracketMeasure L) := bracket_probability hLR
  have hε : 0≤ε := by dsimp [ε]; positivity
  have hs : 0≤S := by linarith
  let B := (2:ℝ)^(20*(L:ℝ))*S
  have hB : 0≤B := by dsimp [B]; positivity
  obtain ⟨hi,hb⟩ := shifted_mixed_bracket Q F (fun v => G v+ε) hq hf (hg.add measurable_const)
    hq0 hf0 (fun p => add_nonneg (hg0 p) hε) L hL hC hB hB hFI (hGI.add (integrable_const ε)) hW hEnd
  have hδ := shifted_loss hLR hs (le_refl B)
  change (2*exp (1-100*(L:ℝ)))*B≤ iStar at hδ
  have hiS : ε≤ iStar := le_mul_of_one_le_right hε hS
  have hh : (∫p, G p+ε ∂bracketMeasure L)=(∫p,G p ∂bracketMeasure L)+ε := by
    rw [integral_add hGI (integrable_const ε),integral_const,probReal_univ,one_smul]
  rw [hh] at hb
  have hG0 : 0≤∫p,G p ∂bracketMeasure L := integral_nonneg fun p => hg0 p
  have hsi : 0≤ iStar := mul_nonneg hε hs
  let T := (∫p,G p ∂bracketMeasure L)+iStar
  have hT : 0≤T := add_nonneg hG0 hsi
  have hq' : (∫p,G p ∂bracketMeasure L)+ε+(2*exp (1-100*(L:ℝ)))*B ≤ 4*T := by dsimp [T]; linarith
  refine ⟨hi, hb.trans ?_⟩
  calc
    _ ≤ C*exp 3*√((∫p,F p ∂bracketMeasure L)+iStar)*√(4*T) := by gcongr
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show √(4:ℝ)=2 by rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]]; dsimp [T]; ring

/-- Identify the genuinely signed bracket only after the local
bound on its already averaged absolute value. -/
theorem signed (signed F G : ℝ→ℝ) (mS : Measurable signed)
    (mF : Measurable F) (mG : Measurable G)
    (nF : ∀p,0≤F p) (nG : ∀p,0≤G p)
    (L : ℕ) (hL : 1≤L) {C S : ℝ} (hC : 0≤C) (hS : 1≤S)
    (iF : Integrable F (bracketMeasure L)) (iG : Integrable G (bracketMeasure L))
    (win : ∀j : ℕ,j<100*L → ∀v∈Icc (10+(j:ℝ)+2) (10+(j:ℝ)+3),
      IntegrableOn signed (Icc (10+(j:ℝ)) (10+(j:ℝ)+1)) ∧
      (∫p in Icc (10+(j:ℝ)) (10+(j:ℝ)+1),|signed p|)≤
        C*√(F v)*√(G v+(2:ℝ)^(-4*(L:ℝ))))
    (endBound : ∀v∈Ioc (endPoint L) (endPoint L+2),
      F v≤(2:ℝ)^(20*(L:ℝ))*S ∧ G v+(2:ℝ)^(-4*(L:ℝ))≤(2:ℝ)^(20*(L:ℝ))*S) :
    let loss := (2:ℝ)^(-4*(L:ℝ))*S
    Integrable signed (bracketMeasure L) ∧
      (∫p,|signed p| ∂bracketMeasure L) ≤
        (2*C*exp 3)*√((∫p,F p ∂bracketMeasure L)+loss)*
          √((∫p,G p ∂bracketMeasure L)+loss) := by
  intro loss
  have mAbs : Measurable (fun p : ℝ=>|signed p|) := by
    simpa only [Real.norm_eq_abs] using mS.norm
  obtain ⟨hi,hb⟩ := multest (fun p=>|signed p|) F G mAbs mF mG
    (fun p=>abs_nonneg _) nF nG L hL hC hS iF iG
    (fun j hj v hv=>⟨(win j hj v hv).1.abs,(win j hj v hv).2⟩) endBound
  have iNorm : Integrable (fun p=>‖signed p‖) (bracketMeasure L) := by
    simpa only [Real.norm_eq_abs] using hi
  exact ⟨(integrable_norm_iff mS.aestronglyMeasurable).mp iNorm,hb⟩

end
end ColdStartV13.V0808GainPrecisionWindows
#assert_standard_axioms ColdStartV13.V0808GainPrecisionWindows.signed
#assert_standard_axioms ColdStartV13.V0808GainPrecisionWindows.multest
#print axioms ColdStartV13.V0808GainPrecisionWindows.signed
