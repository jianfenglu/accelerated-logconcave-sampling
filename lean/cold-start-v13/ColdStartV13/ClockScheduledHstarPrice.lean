import ColdStartV13.ClockScheduledDataCore
import ColdStartV13.ClockScheduledRetainedColumn
/-! §6.2, Eq. table-price for the selected moderate schedule and its original
C¹ target: the physical coefficient word, numerical observations, reduced
momentum column, and local scalar trajectory are constructed below. -/
namespace ColdStartV13.ClockScheduledHstarPrice
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledPathWords
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitActualPathHessianPrice ColdStartV13.ClockActualSurvivalRows
open ColdStartV13.ClockPathSpareRieszBank ColdStartV13.VisitPrecisionAverage
open ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead ColdStartV13.GainActualForwardClock
open ColdStartV13.ImplicitRowKernelExact ColdStartV13.V13PosteriorForce
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.VisitShift
open InformationTheory
open scoped ENNReal NNReal ContDiff
noncomputable section

namespace Data
variable {D : ℕ} (C : Data D)

abbrev Idx := Option (Discrete C.p C.H)
abbrev ClockChoice := Root C.p→Prefix C.p C.H→Set.Icc (0:ℝ) 1
abbrev Y := Retained C.p C.H D
def w (t : ℝ) (u : C.ClockChoice) (j : C.Idx) : Word C.p C.Y (Space D) := row C.q C.L t (fun i a => (u i a:ℝ)) j
def obs (t : ℝ) (u : C.ClockChoice) (j : C.Idx) (x : Space D) (y : C.Y) (i : Fin (C.w t u j).size) : Space D :=
  render C.frame (reads C.p C.H D) ((C.w t u j).slots i) (x,y)
theorem gain {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice) (j : C.Idx) :
    (∑ i,((C.w t u j).d i)^2)<1 :=
  sub_pos.mp (row_nonzero C.frame t ht.1 ht.2 (fun i a => (u i a:ℝ)) j)
theorem reg {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice) (j : C.Idx) :
    ContDiff ℝ 2 (pathPotential C.U C.a (C.w t u j).d) :=
  (path_potential_regular C.hk C.pars.1 (C.gain ht u j) C.hU C.hsc C.hlip C.x₀ C.hmode).1

theorem axis_exists {r : ℝ} (hr : 0<r) (hr1 : r≤1) :
    ∃ S : LocalAxis C.U C.a r,S.gain=endpoint (C.q^2) := by
  let v := endpoint (C.q^2)
  have hq := C.frame.q_ceil
  have hpos := sq_pos_of_pos C.frame.q_pos
  have hSQ : 0<1-(C.q^2)^2 := by nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hq)]
  have hv : 0<v := Real.sqrt_pos.mpr hSQ
  have hv1 : v<1 := by
    have hs : v^2=1-(C.q^2)^2 := Real.sq_sqrt hSQ.le
    nlinarith [sq_pos_of_pos hpos]
  let μ := gibbs (scaledPotential C.U C.a)
  let f := meanForce μ (scaledPotential C.U C.a)
  let K : ℝ≥0 := ⟨C.a,C.pars.1.le⟩
  have hF : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set (Space D))) :=
    actual_meanForce_joint_smooth C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode 1
  have hK (z : ℝ) (hz : 0<z) (hz1 : z≤r) : LipschitzWith K (f z) :=
    actual_meanForce_lipschitz C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode z hz (hz1.trans hr1)
  obtain ⟨e,b,he,hb,A,_,hA₀,_,_,hDt⟩ := smooth_even_angle_flow hr hv hv1 f hF K hK
  let S := fun (x : Space D×Space D) (t : ℝ) => A t 0 x.1 x.2
  have hsmall : C.a*r^2≤1 := (mul_le_of_le_one_right C.pars.1.le (pow_le_one₀ hr.le hr1)).trans C.pars.2.1
  refine ⟨⟨v,hv,hv1,hsmall,S,?_⟩,rfl⟩
  intro z
  refine ⟨hA₀ 0 z.1 z.2,fun t ht => ?_⟩
  have hh := hDt t ⟨by linarith [ht.1],ht.2.trans_lt hb⟩ 0
    (show |(0:ℝ)|≤e by simpa using he.le) z.1 z.2
  simpa [S] using hh.hasDerivWithinAt (s:=Icc 0 v)

def loc (j : C.Idx) : Bool :=
  match j with
  | some (some (_,some (_,none))) => true
  | _ => false

def axis {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice) (j : C.Idx) :
    Option (LocalAxis C.U C.a (pathRadius (C.w t u j).d)) := by
  let r := pathRadius (C.w t u j).d
  have h0 : 0<r := Real.sqrt_pos.mpr (sub_pos.mpr (C.gain ht u j))
  have h1 : r≤1 := Real.sqrt_le_one.mpr (by
    have hh : 0≤∑ i,((C.w t u j).d i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith)
  exact if C.loc j then some (Classical.choose (C.axis_exists h0 h1)) else none

def Z {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (Λ : Measure (Space D×Space D)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (j : C.Idx) (s : ℝ) : ℝ≥0∞ :=
  (phasePrices Λ (embedding C.p C.H ζ) (amplitude (normFactor C.p C.H ζ) s) (C.reg ht u j)
    (C.obs t u j) C.L).2

def bank {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (Λ : Measure (Space D×Space D)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (j : C.Idx) (s : ℝ) : ℝ≥0∞ :=
  wholeRow Λ (embedding C.p C.H ζ) (amplitude (normFactor C.p C.H ζ) s)
    (C.reg ht u j) (C.obs t u j) C.L (fun _ => C.axis ht u j)

theorem measurable_Z {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (Λ : Measure (Space D×Space D)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (j : C.Idx) : Measurable (C.Z ht u Λ ζ j) :=
  primitive_K_measurable C.frame C.p1 (reads C.p C.H D) _ Λ (embedding C.p C.H ζ)
    _ (norm_sq_bounds C.p1 C.H ζ).2 C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode
    (C.w t u j).d (C.gain ht u j) C.L

def excess (Λ : Measure (Space D×Space D)) (ν : Measure (Space D)) : ℝ≥0∞ :=
  ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian (Space D)))).toReal-(klDiv Λ.fst ν).toReal)

def pref := (3:ℝ≥0∞)*(1+ENNReal.ofReal (8*(endPoint C.L+2)^2*Real.exp 3))
def tau := ENNReal.ofReal (10*C.a*(endPoint C.L+2)*Real.exp (1-100*(C.L:ℝ)))

theorem row_price {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (Λ : Measure (Space D×Space D)) [IsProbabilityMeasure Λ]
    (ν : Measure (Space D)) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian (Space D)))≠⊤)
    (ζ : Reduction C.p C.H) (j : C.Idx) (s : ℝ) :
    C.bank ht u Λ ζ j s ≤ C.pref*(C.Z ht u Λ ζ j s+C.tau*excess Λ ν) := by
  have hA (x : Space D) (i) : Measurable (fun y => C.obs t u j x y i) :=
    (render_continuous C.frame (reads C.p C.H D) C.p1 _).measurable.comp (measurable_const.prodMk measurable_id)
  exact actual_whole_row_price Λ ν hKL _ (embedding_unit C.p1 _ ζ) _
    (amplitude_bound (norm_sq_bounds C.p1 C.H ζ).2 s) C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode
    (C.w t u j).d (C.gain ht u j) (C.obs t u j) hA C.L C.pars.2.2 (fun _ => C.axis ht u j)

def floorBound := ENNReal.ofReal (max 1 ((1/(2*(C.n:ℝ)))^2)⁻¹)
def tailScale := ENNReal.ofReal (10*(endPoint C.L+2))
def coefficient := (Fintype.card C.Idx:ℝ≥0∞)*(C.floorBound+C.pref*(C.floorBound+C.tailScale))

def localMaximum (step : ℕ) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (Λ : Measure (Space D×Space D)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) : ℝ≥0∞ :=
  ⨆ j : C.Idx,ENNReal.ofReal ((j.elim t (ClockScheduledTableAddresses.time C.p C.H))^2)*
    (∫⁻ s,C.Z ht u Λ ζ j s ∂ClockSurvivalTablePrice.survivalMeasure D step)

def maximum (step : ℕ) (Λ : Measure (Space D×Space D)) [IsProbabilityMeasure Λ] : ℝ≥0∞ :=
  ⨆ t : Icc (0:ℝ) (1/2),⨆ u : C.ClockChoice,⨆ ζ : Reduction C.p C.H,C.localMaximum step t.2 u Λ ζ

theorem selected_actual_Hstar_table (step : ℕ) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (Λ : Measure (Space D×Space D)) [IsProbabilityMeasure Λ] (ν : Measure (Space D)) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian (Space D)))≠⊤) (ζ : Reduction C.p C.H) (Ipos : ℝ≥0∞) :
    let ξ := ENNReal.ofReal (Precision.ξ C.A C.k C.κ)
    let ε₀ := ENNReal.ofReal (Precision.ε₀ C.A C.k)
    (∫⁻ s,(∑ j : Discrete C.p C.H,C.bank ht u Λ ζ (some j) s)+
      ENNReal.ofReal (t^2)*C.bank ht u Λ ζ none s ∂ClockSurvivalTablePrice.survivalMeasure D step) ≤
      C.coefficient*(C.maximum step Λ+Ipos+ξ*excess Λ ν+ε₀^2) := by
  classical
  intro ξ ε₀
  have hk := C.k16
  have hn : 0<C.n := by unfold n Precision.n Precision.M₀; positivity
  have hc : 0 < 1/(2*(C.n:ℝ)) := by positivity
  have hs := ClockScheduledTableAddresses.scheduled_count_and_floor (A:=C.A) (K:=C.k) (s:=C.s)
    (by have := C.hA;omega) C.k16 rfl
  let Z := C.Z ht u Λ ζ
  let V := C.bank ht u Λ ζ
  let M := C.localMaximum step ht u Λ ζ
  let W := excess Λ ν
  let μ := ClockSurvivalTablePrice.survivalMeasure D step
  have hC : C.pref≠⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.ofReal_ne_top⟩)
  have hZ (j) : AEMeasurable (Z j) μ := (C.measurable_Z ht u Λ ζ j).aemeasurable
  have hprice := ClockSurvivalUpperTable.upper_table D step Z V t ht.1 (ht.2.trans (by norm_num))
    (ClockScheduledTableAddresses.time C.p C.H) hc hs.2 hC hZ (C.row_price ht u Λ ν hKL ζ)
  have hbase : (∫⁻ s,(∑ j : Discrete C.p C.H,V (some j) s)+ENNReal.ofReal (t^2)*V none s ∂μ) ≤
      (Fintype.card C.Idx:ℝ≥0∞)*(C.floorBound*M+C.pref*(C.floorBound*M+C.tau*W)) := by
    apply le_trans _ hprice
    apply lintegral_mono
    intro s
    exact add_le_add (Finset.sum_le_sum (fun j _ => self_le_add_left _ _))
      (mul_le_mul_right (self_le_add_left _ _) _)
  have hT := selected_budget_in_T (d:=D) C.hA C.hk C.hku (Fintype.card C.Idx) C.floorBound M C.pref W Ipos
  have hM : M≤C.maximum step Λ := by
    apply le_iSup_of_le (⟨t,ht⟩ : Icc (0:ℝ) (1/2))
    apply le_iSup_of_le u
    exact le_iSup (fun r => C.localMaximum step ht u Λ r) ζ
  apply (hbase.trans hT).trans
  change C.coefficient*(M+Ipos+ξ*W+ε₀^2) ≤ C.coefficient*(C.maximum step Λ+Ipos+ξ*W+ε₀^2)
  gcongr

/-- A single universal polynomial for the manuscript's O_q factor. -/
def pricePolynomial (b : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (4*b^4)*(ENNReal.ofReal (4*b^2)+
    3*(1+ENNReal.ofReal (8*(112*b^3)^2*Real.exp 3))*
      (ENNReal.ofReal (4*b^2)+ENNReal.ofReal (1120*b^3)))

theorem coefficient_poly : C.coefficient ≤ pricePolynomial C.q⁻¹ := by
  let b : ℝ := (C.n:ℝ)^C.k
  have hA : 1≤C.A := by have := C.hA;omega
  have hk0 : C.k≠0 := (lt_of_lt_of_le (by decide : 0<16) C.k16).ne'
  have hkn : C.k≤C.n :=
    (Nat.le_self_pow (by omega : C.A≠0) C.k).trans (Nat.le_self_pow (by decide : 4≠0) (C.k^C.A))
  have hn : 1≤C.n := (show 1≤C.k by have := C.k16;omega).trans hkn
  have hnb : C.n≤C.n^C.k := Nat.le_self_pow hk0 C.n
  have hkb : C.k≤C.n^C.k := hkn.trans hnb
  have hb : 1≤b := by
    change (1:ℝ)≤(C.n:ℝ)^C.k
    exact one_le_pow₀ (by exact_mod_cast hn)
  have hb3 : 1≤b^3 := one_le_pow₀ hb
  have hL : (C.L:ℝ)≤b^3 := by
    change (C.L:ℝ)≤((C.n:ℝ)^C.k)^3
    exact_mod_cast (Precision.bits_le C.k16 (s:=C.s) rfl C.cut).trans (Nat.pow_le_pow_left hkb 3)
  have hP : endPoint C.L+2≤112*b^3 := by unfold endPoint; linarith
  have hPe : 0≤endPoint C.L+2 := by unfold endPoint; positivity
  have hncN := (scheduled_count_and_floor hA C.k16 (s:=C.s) rfl).1
  have hnc : (Fintype.card C.Idx:ℝ≥0∞)≤ENNReal.ofReal (4*b^4) := by
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    dsimp [b]
    exact_mod_cast hncN
  have hnbR : (C.n:ℝ)≤b := by dsimp [b]; exact_mod_cast hnb
  have hD : C.floorBound≤ENNReal.ofReal (4*b^2) := by
    apply ENNReal.ofReal_le_ofReal
    apply max_le
    · nlinarith [one_le_pow₀ (n:=2) hb]
    · rw [one_div,inv_pow,inv_inv]
      nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg C.n) hnbR 2]
  have hp : C.pref≤3*(1+ENNReal.ofReal (8*(112*b^3)^2*Real.exp 3)) := by
    unfold pref
    gcongr
  have he : C.tailScale≤ENNReal.ofReal (1120*b^3) := ENNReal.ofReal_le_ofReal (by linarith)
  have hq : C.q⁻¹=b := by unfold q b Precision.q n; rw [inv_inv]
  rw [hq]
  exact mul_le_mul' hnc (add_le_add hD (mul_le_mul' hp (add_le_add hD he)))

theorem eq_table_price (step : ℕ) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (Λ : Measure (Space D×Space D)) [IsProbabilityMeasure Λ] (ν : Measure (Space D)) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian (Space D)))≠⊤) (ζ : Reduction C.p C.H) (Ipos : ℝ≥0∞) :
    (∫⁻ s,(∑ j : Discrete C.p C.H,C.bank ht u Λ ζ (some j) s)+
      ENNReal.ofReal (t^2)*C.bank ht u Λ ζ none s ∂ClockSurvivalTablePrice.survivalMeasure D step) ≤
      pricePolynomial C.q⁻¹*(C.maximum step Λ+Ipos+
        ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*excess Λ ν+ENNReal.ofReal (Precision.ε₀ C.A C.k)^2) :=
  (C.selected_actual_Hstar_table step ht u Λ ν hKL ζ Ipos).trans (mul_le_mul_left C.coefficient_poly _)

end Data
end
end ColdStartV13.ClockScheduledHstarPrice
