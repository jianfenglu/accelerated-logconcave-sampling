import ColdStartV13.VisitTerminalScheduled
namespace ColdStartV13.VisitTerminalSelectedTable
open ColdStartV13.VisitTerminalScheduled
open ColdStartV13.VisitCoefficientScheduledBank ColdStartV13.VisitTerminalNativeHessian
open ColdStartV13.KineticPhaseEntropyBudget ColdStartV13.TauCetiPort InformationTheory
open Finset Real Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientOmegaPrice
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitActualPathHessianPrice
open ColdStartV13.VisitActualPathPriceExternal ColdStartV13.ClockPathSpareRieszBank
open ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitMomentumRegression ColdStartV13.OuterTableColumns
open scoped ENNReal
open ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitPrecisionAverage
open ColdStartV13.ClockScheduledHstarPrice
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def rowBudget (C : Data d) (t : ℝ) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsFiniteMeasure Λ] (ζ : Reduction C.p C.H) (s p₀ : ℝ) (j : C.Idx) : ℝ≥0∞ :=
  let v := direction C.p C.H ζ
  let b := amplitude (normFactor C.p C.H ζ) s
  let w := (C.w t u j).d
  let P := fun x=>Λ.condKernel x
  ∫⁻ x,(∫⁻ p : ℝ in Set.Icc p₀ (p₀+1),∫⁻ y,rowPrice (P x) v b p C.U C.a w x (C.obs t u j x) y
    ∂(sourceRetainedJoint (P x) (axis (gain p) (full (gain p) (retained C.p C.H ζ s))) (gain p)).fst) ∂Λ.fst

theorem card_scale (C : Data d) {p₀ : ℝ} (hp : 10≤p₀) (hmax : p₀≤endPoint C.L+6) :
    (Fintype.card C.Idx:ℝ)*(5*C.a*(p₀+2)+40*C.a*(p₀+2)^3)≤180*118^3*C.q⁻¹^13*C.a := by
  let b : ℝ := (C.n:ℝ)^C.k
  let k := 5*C.a*(p₀+2)+40*C.a*(p₀+2)^3
  have hA : 1≤C.A := by have := C.hA;omega
  have hk0 : C.k≠0 := (lt_of_lt_of_le (by decide : 0<16) C.k16).ne'
  have hkn : C.k≤C.n :=
    (Nat.le_self_pow (by omega : C.A≠0) C.k).trans (Nat.le_self_pow (by decide : 4≠0) (C.k^C.A))
  have hn : 1≤C.n := (show 1≤C.k by have := C.k16;omega).trans hkn
  have hnb : C.n≤C.n^C.k := Nat.le_self_pow hk0 C.n
  have hkb : C.k≤C.n^C.k := hkn.trans hnb
  have hb : 1≤b := one_le_pow₀ (by exact_mod_cast hn)
  have hb3 : 1≤b^3 := one_le_pow₀ hb
  have hL : (C.L:ℝ)≤b^3 := by
    change (C.L:ℝ)≤((C.n:ℝ)^C.k)^3
    exact_mod_cast (Precision.bits_le C.k16 (s:=C.s) rfl C.cut).trans (Nat.pow_le_pow_left hkb 3)
  have hmax' : p₀+2≤118*b^3 := by unfold endPoint at hmax; linarith
  have hp' : 1≤p₀+2 := by linarith
  have hp3 : p₀+2≤(p₀+2)^3 := le_self_pow₀ hp' (by decide)
  have hncN := (scheduled_count_and_floor hA C.k16 (s:=C.s) rfl).1
  have hnc : (Fintype.card C.Idx:ℝ)≤4*b^4 := by dsimp only [b];exact_mod_cast hncN
  have hq : C.q⁻¹=b := by unfold Data.q b Precision.q Data.n;rw [inv_inv]
  have hK : k≤45*C.a*(118*b^3)^3 := by
    dsimp only [k]
    have hP := pow_le_pow_left₀ (by linarith : 0≤p₀+2) hmax' 3
    have h₁ := mul_le_mul_of_nonneg_left hp3 C.pars.1.le
    have h₂ := mul_le_mul_of_nonneg_left hP C.pars.1.le
    nlinarith only [h₁,h₂]
  have hp0 : 0≤p₀+2 := by linarith
  have hpos : 0<C.a := C.pars.1
  have htot : (Fintype.card C.Idx:ℝ)*k≤180*118^3*C.q⁻¹^13*C.a := by
    rw [hq]
    refine (mul_le_mul hnc hK (by dsimp only [k]; positivity) (by positivity)).trans_eq ?_
    ring
  exact htot

/-- Explicit O_q bound, uniform up to p_*+6, including the number of every
discrete comparison address plus the arbitrary continuous initial address.
The real bound is polynomial in q^{-1}, independent of the state dimension. -/
theorem selected (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (ζ : Reduction C.p C.H) (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) {p₀ : ℝ}
    (hp : 10≤p₀) (hmax : p₀≤endPoint C.L+6) :
    (∑ j : C.Idx,rowBudget C t u Λ ζ s p₀ j) ≤
      ENNReal.ofReal (180*(118:ℝ)^3*C.q⁻¹^13*C.a)*
      ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal) := by
  let G := ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal)
  let k := 5*C.a*(p₀+2)+40*C.a*(p₀+2)^3
  have htot := card_scale C hp hmax
  have hper (j : C.Idx) : rowBudget C t u Λ ζ s p₀ j≤ENNReal.ofReal k*G :=
    per_phase_row C ht u Λ ν hKL ζ s hs j hp
  calc
    _ ≤ ∑ _ : C.Idx, ENNReal.ofReal k*G := sum_le_sum (fun j _=>hper j)
    _ = ENNReal.ofReal ((Fintype.card C.Idx:ℝ)*k)*G := by
      simp only [sum_const,card_univ,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity : 0≤(Fintype.card C.Idx:ℝ)),
        ENNReal.ofReal_natCast,mul_assoc]
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal htot) _

/-- For the actual threshold A≥16(cutoff+10) even this conservative
curvature-table polynomial is absorbed by the manuscript's a=q^A. -/
theorem absorption (C : Data d) : 180*(118:ℝ)^3*C.q⁻¹^13*C.a ≤ 1 := by
  have hq : 0<C.q := C.frame.q_pos
  have hq2 : C.q^2≤1/2 := C.frame.q_ceil
  have hq1 : C.q≤1 := by nlinarith only [hq2,sq_nonneg (C.q-1)]
  have hA : 60≤C.A-13 := by have := C.hA;omega
  have hpow : C.q^(C.A-13) ≤ (1/2:ℝ)^30 :=
    (pow_le_pow_of_le_one hq.le hq1 hA).trans (by
      rw [show (60:ℕ)=2*30 by decide,pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) hq2 30)
  have hsplit : C.q⁻¹^13*C.a=C.q^(C.A-13) := by
    change C.q⁻¹^13*C.q^C.A=C.q^(C.A-13)
    calc
      _ = C.q⁻¹^13*(C.q^13*C.q^(C.A-13)) := by rw [←pow_add];congr 2;omega
      _ = _ := by rw [←mul_assoc,←mul_pow,inv_mul_cancel₀ hq.ne',one_pow,one_mul]
  rw [mul_assoc,hsplit]
  calc
    _ ≤ 180*(118:ℝ)^3*(1/2:ℝ)^30 := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ ≤ 1 := by norm_num

theorem selected_le_excess (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (ζ : Reduction C.p C.H) (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) {p₀ : ℝ}
    (hp : 10≤p₀) (hmax : p₀≤endPoint C.L+6) :
    (∑ j : C.Idx,rowBudget C t u Λ ζ s p₀ j) ≤
      ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal) := by
  refine (selected C ht u Λ ν hKL ζ s hs hp hmax).trans ?_
  have h := ENNReal.ofReal_le_ofReal (absorption C)
  rw [ENNReal.ofReal_one] at h
  simpa only [one_mul] using mul_le_mul_left h (ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal))
end
end ColdStartV13.VisitTerminalSelectedTable
#print axioms ColdStartV13.VisitTerminalSelectedTable.selected_le_excess
#print axioms ColdStartV13.VisitTerminalSelectedTable.selected
