import ColdStartV13.VisitStackObservedLagSum
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import ColdStartV13.VisitNativeChronologicalBridge
import ColdStartV13.VisitStackActualLagCovector

namespace ColdStartV13.VisitStackLagOmegaPrice
open Set MeasureTheory Finset ContinuousLinearMap
open ColdStartV13.VisitStackObservedLagSum ColdStartV13.VisitStackScaledReadRows
open ColdStartV13.VisitStackLagEnergy ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackRoutedSmall
open ColdStartV13.VisitStackScaledPath
open scoped ENNReal BigOperators
noncomputable section
variable {Ω E X : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {n : ℕ}

/-- Native output lag budget on any one measure, including the joint
survival/precision law in Ω. The ENNReal form makes no extra
integrability demand on the not-yet-paid observed score. -/
theorem output (P : Program E n) (hP : weightsOk P) (μ : Measure Ω)
    (J : X→L[ℝ](E×Array E n)) (hJ : ‖J‖≤1)
    (m : Ω→ReadIdx n→E) (g : Ω→X)
    (hCov : ∀ᵐ w ∂μ,∀v,inner ℝ (g w) v=
      ∑i,inner ℝ (m w i) (takeRead i (outRead P (J v))))
    (hM : ∀i,AEMeasurable (fun w=>ENNReal.ofReal (‖m w i‖^2)) μ) :
    (∫⁻w,ENNReal.ofReal (‖g w‖^2) ∂μ)≤
      ENNReal.ofReal ((3*(n:ℝ)+2)*(2*(2+2*(n:ℝ)))^2)*
        ∑i,∫⁻w,ENNReal.ofReal (‖m w i‖^2) ∂μ := by
  let D := (outRead P).comp J
  let C := fun i=>(takeRead i).comp D
  let L := (3*(n:ℝ)+2)*(2*(2+2*(n:ℝ)))^2
  have hL : 0≤L := by dsimp [L];positivity
  have hD : ‖D‖≤2*(2+2*(n:ℝ)) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (outRead_price P hP) hJ (norm_nonneg J) (by positivity)).trans_eq (mul_one _))
  have hC : ∑i,‖C i‖^2≤L := coordinate_price D hD
  have hBound : ∀ᵐ w ∂μ,ENNReal.ofReal (‖g w‖^2)≤
      ENNReal.ofReal L*∑i,ENNReal.ofReal (‖m w i‖^2) := by
    filter_upwards [hCov] with w hw
    have hh := lag_energy (fun (_:ReadIdx n)=>(1:ℝ)) (fun _=>by norm_num) C (m w) (g w) hw
    simp only [one_smul,inv_one] at hh
    have he := ENNReal.ofReal_le_ofReal
      (hh.trans (mul_le_mul_of_nonneg_right hC (sum_nonneg fun i _=>sq_nonneg ‖m w i‖)))
    simpa only [ENNReal.ofReal_mul hL,ENNReal.ofReal_sum_of_nonneg (fun i _=>sq_nonneg ‖m w i‖)] using he
  have hMS : AEMeasurable (fun w=>∑i,ENNReal.ofReal (‖m w i‖^2)) μ :=
    Finset.aemeasurable_fun_sum _ (fun i _=>hM i)
  calc
    _ ≤ ∫⁻w,ENNReal.ofReal L*∑i,ENNReal.ofReal (‖m w i‖^2) ∂μ := lintegral_mono_ae hBound
    _ = _ := by
      rw [lintegral_const_mul'' _ hMS,lintegral_finsetSum' _ (fun i _=>hM i)]
end
end ColdStartV13.VisitStackLagOmegaPrice
#print axioms ColdStartV13.VisitStackLagOmegaPrice.output

namespace ColdStartV13.VisitStackHilbertLag
open Finset MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitStackArrayRows ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackRoutedSmall
open ColdStartV13.VisitStackTapeIso ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitStackObservedLagSum ColdStartV13.VisitStackScaledReadRows
open ColdStartV13.VisitStackActualReferenceProduct ColdStartV13.VisitStackActualRelativeLog
open ColdStartV13.VisitStackActualLagCovector ColdStartV13.VisitStackBookLagAssembly
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackArrayScale ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaledObservedRead
open scoped ContDiff BigOperators ENNReal
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "Z" => ArraySpace m d
local notation "H" => WithLp 2 (X×Z)
local notation "A" => Array X n
local notation "T" => X×A

/-- Original full Hilbert tape with the physical selected slots;
no redundant coordinates or minimum-radius factor. -/
def select (r : Slots m n) : H→L[ℝ]T :=
  (selectPair r).comp (WithLp.prodContinuousLinearEquiv 2 ℝ X Z).toContinuousLinearMap

theorem select_norm (r : Slots m n) : ‖select (d:=d) r‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  change ‖selectPair r (w.fst,w.snd)‖≤1*‖w‖
  rw [select_pair,one_mul,Prod.norm_def]
  apply max_le (WithLp.norm_fst_le (p:=2) (α:=X) (β:=Z) w)
  apply max_le_all_rows
  intro i
  have he : read i (selectArray r w.snd)=readBlock (label r i) w.snd := by
    change read i ((splitCLM n (r.pack (0,w.snd))).2)=_
    rw [split_second,read_pack]
    rfl
  rw [he]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2≠0)).1 ?_
  have h : ‖readBlock (label r i) w.snd‖^2≤‖w.snd‖^2 := by
    rw [full_energy w.snd]
    exact single_le_sum (fun i _=>sq_nonneg ‖readBlock i w.snd‖) (mem_univ (label r i))
  exact h.trans (pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_snd_le (p:=2) (α:=X) (β:=Z) w) 2)

def score (r : Slots m n) (c : T≃T) (raw obs : T→ℝ) (w : H) : H :=
  let J := select (d:=d) r
  (toDual ℝ H).symm
    (((fderiv ℝ obs (J w))-(fderiv ℝ raw (c.symm (J w)))).comp J)

/-- There is one exact continuous family of physical mark vectors for
every scaled observed tape. It is attached to the native raw likelihood by
the fixed chronological chart. This is the selected-tape restriction;
the separate ParallelLag lemma retains the full ambient complement.
The actual score estimate now follows without an assumed hRow identity,
a chosen Gaussian replacement, or an integrability premise on the score. -/
theorem paid_native {ν : Measure X} [IsProbabilityMeasure ν] {R : Radii n}
    {P : Program X n} {r : ℝ} {c₀ : Tape X n≃Tape X n}
    {j : Fin (n+1)→Tape X n→ℝ} (B : Book ν R P r c₀ j) (hr : 0<r)
    (hP : weightsOk (scaled R P)) (r₀ : Slots m n)
    (f : Tape X n→ℝ) (hf : ∀y,0<f y) (hF : ContDiff ℝ 2 f) :
    let D := (scalePair R).symm.trans (tapeIso n : T≃L[ℝ]Tape X n)
    let c := (D.toEquiv.trans c₀).trans D.symm.toEquiv
    let raw := relative f (rawRef ν)
    let obs := relative (observed c₀ f) (obsRef ν P r)
    let J := select (d:=d) r₀
    ∃ M : H→ReadIdx n→X, Continuous M ∧
      (∀w, Marked ν R P c₀ j (D (J w)) (fderiv ℝ raw (c₀.symm (D (J w)))) (M w)) ∧
      ∀ γ : Measure H,
        (∫⁻w, ENNReal.ofReal (‖score r₀ c (raw ∘ D) (obs ∘ D) w‖^2) ∂γ) ≤
          ENNReal.ofReal ((3*(n:ℝ)+2)*(2*(2+2*(n:ℝ)))^2)*
            ∑i,∫⁻w, ENNReal.ofReal (‖M w i‖^2) ∂γ := by
  intro D c raw obs J
  obtain ⟨m,hm,h⟩ := scaled_family B hr f hf hF
  let M := fun w=>m (J w)
  refine ⟨M,hm.comp J.continuous,fun w=>(h (J w)).1,fun γ=>?_⟩
  refine VisitStackLagOmegaPrice.output (scaled R P) hP γ J (select_norm r₀) M
    (score r₀ c (raw ∘ D) (obs ∘ D)) ?_ ?_
  · apply Filter.Eventually.of_forall
    intro w v
    change inner ℝ ((toDual ℝ H).symm
      (((fderiv ℝ (obs ∘ D) (J w))-(fderiv ℝ (raw ∘ D) (c.symm (J w)))).comp J)) v=_
    rw [toDual_symm_apply,ContinuousLinearMap.comp_apply,_root_.sub_apply]
    exact (h (J w)).2 (J v)
  · intro i
    exact ((((continuous_apply i).comp (hm.comp J.continuous)).norm.pow 2).measurable.ennreal_ofReal).aemeasurable
end
end ColdStartV13.VisitStackHilbertLag
#print axioms ColdStartV13.VisitStackHilbertLag.select_norm
#print axioms ColdStartV13.VisitStackHilbertLag.paid_native
