import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectRelativeSquares
import ColdStartV13.V0808DirectYoungL1
import ColdStartV13.V0808DirectSharpNativeRay
import ColdStartV13.V0808DirectNativeProject
import ColdStartV13.V0808GainTableMaximumFinite
/-! Scalar-only join on the exact old-half-clock zero sum. No heavyweight
native leaf has to be imported into this consumer. The zero input is explicit;
this is a bridge, not the unconditional V08.08 theorem. -/
namespace ColdStartV13.V0808DirectScalarAbsorption
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledHstarPrice.Data (pricePolynomial excess)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.ComparisonTableBounds (scheduled_row_inputs)
open ColdStartV13.V0808DirectLeafAverage (actualAvg)
open ColdStartV13.V0808DirectPhysicalSquarePrice (scoreEnergy deltaEnergy poly poly_nonneg)
open ColdStartV13.V0808DirectNativeWindow (Tape Shared)
open ColdStartV13.V0808DirectTapeFields (pertSq render)
open ColdStartV13.VisitCoefficientOmegaPrice (bill)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)
def base (C : Data d) : ℝ := (2:ℝ)^C.L
def polynomial (C : Data d) : ℝ≥0∞ := 1+ENNReal.ofReal (poly C)*pricePolynomial C.q⁻¹
def budget (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) (Ipos : ℝ≥0∞) :=
  C.maximum step Λ+Ipos+ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*excess Λ ν+
    ENNReal.ofReal (Precision.ε₀ C.A C.k)^2

private theorem epsilon_le_a (C:Data d): (base C)⁻¹ ≤ C.a:=by
  have A4:4≤C.A:=by have:=C.hA;omega
  have h4:4*C.A≤C.k:=calc
    _=C.A*4:=Nat.mul_comm _ _
    _≤C.A*C.A:=Nat.mul_le_mul_left _ A4
    _=C.A^2:=(pow_two _).symm
    _≤C.k:=C.cut
  have hA:C.A≤C.k/4:=by omega
  have hq:0<C.q:=C.frame.q_pos
  have hA₀:90≤C.A:=by have:=C.hA;omega
  obtain ⟨_,_,hQ,_,_,_,_⟩:=scheduled_row_inputs hA₀ C.k16 rfl C.cut
  have hq1:C.q≤1:=hQ.trans (by norm_num)
  have hε:C.q^(C.k/4)=(base C)⁻¹:=Precision.ε₀_dyadic C.k16 rfl
  rw [←hε]
  exact pow_le_pow_of_le_one hq.le hq1 hA

private theorem exact_real (C:Data d):2*((base C)⁻¹)^4≤C.a*((base C)⁻¹)^2:=by
  let ε:ℝ:=(base C)⁻¹
  have D:2≤base C:=by
    unfold base
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) C.pars.2.2
  have d0:0<base C:=lt_of_lt_of_le (by norm_num) D
  have h0:0≤ε:=inv_nonneg.mpr d0.le
  have h2:ε≤1/2:=by simpa only [one_div] using (inv_le_inv₀ d0 (by norm_num:(0:ℝ)<2)).2 D
  have h:2*ε^2≤ε:=by nlinarith only [mul_le_mul_of_nonneg_right h2 h0]
  calc 2*ε^4=(2*ε^2)*ε^2:=by ring
       _≤_:=mul_le_mul_of_nonneg_right (h.trans (epsilon_le_a C)) (sq_nonneg ε)

private theorem anchor (C:Data d) (T:ℝ≥0∞) (hT:ENNReal.ofReal ((base C)⁻¹^2)≤T):
    2*ENNReal.ofReal ((base C)⁻¹^4)≤ENNReal.ofReal C.a*T:=by
  calc 2*ENNReal.ofReal ((base C)⁻¹^4)=ENNReal.ofReal (2*((base C)⁻¹)^4):=by
        rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))];norm_num
       _≤ENNReal.ofReal (C.a*((base C)⁻¹)^2):=ENNReal.ofReal_le_ofReal (exact_real C)
       _≤_:=by rw [ENNReal.ofReal_mul C.pars.1.le];exact mul_le_mul_right hT _

/-- The actual additive origin allowance in the manuscript, not an assumed
polynomial lower bound for a new budget. -/
private theorem manuscript (C:Data d) (M J ξ K:ℝ≥0∞):
    2*ENNReal.ofReal ((base C)⁻¹^4)≤ENNReal.ofReal C.a*
      (M+J+ξ*K+ENNReal.ofReal ((base C)⁻¹^2)):=by
  apply anchor C
  calc ENNReal.ofReal ((base C)⁻¹^2)=0+ENNReal.ofReal ((base C)⁻¹^2):=(zero_add _).symm
       _≤_:=add_le_add zero_le le_rfl

theorem actual (C : Data d) (step : ℕ) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) (M : Measure (Tape C)) (hM : Shared C step Λ ζ M) :
    let S := ∫⁻t in I, actualAvg C step Λ (fun _=>scoreEnergy C t Λ ζ 0)
    let D := ∫⁻t in I, actualAvg C step Λ (fun _=>deltaEnergy C t Λ ζ 0)
    let T := budget C step Λ ν Ipos
    S+D ≤ ENNReal.ofReal ((base C)⁻¹^4) →
      (∫⁻y,pertSq C (render C Λ ζ y) ∂M) ≤
        4*(ENNReal.ofReal (1/2:ℝ)*ENNReal.ofReal C.a*polynomial C*T) := by
  intro S D T h₀
  let ε := ENNReal.ofReal ((base C)⁻¹^4)
  let r := ENNReal.ofReal (1/2:ℝ)
  let F := ENNReal.ofReal (poly C*C.a)*bill C step Λ ν Ipos
  have hε : Precision.ε₀ C.A C.k=(base C)⁻¹ := Precision.ε₀_dyadic C.k16 rfl
  have hn : 0≤(base C)⁻¹ := by unfold base; positivity
  have hfloor : ENNReal.ofReal ((base C)⁻¹^2)=ENNReal.ofReal (Precision.ε₀ C.A C.k)^2 :=
    (ENNReal.ofReal_pow hn 2).trans (congrArg (fun e : ℝ=>ENNReal.ofReal e^2) hε.symm)
  have he := manuscript C (C.maximum step Λ) Ipos
    (ENNReal.ofReal (Precision.ξ C.A C.k C.κ)) (excess Λ ν)
  rw [hfloor] at he
  change 2*ε≤ENNReal.ofReal C.a*T at he
  have hhalf : r*2=1 := by
    change ENNReal.ofReal (1/2:ℝ)*2=1
    rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2)]
    norm_num
  have hzero : ε ≤ r*(ENNReal.ofReal C.a*T) := by
    calc ε = r*(2*ε) := by rw [←mul_assoc,hhalf,one_mul]
         _ ≤ _ := mul_le_mul_right he r
  have hrel := V0808DirectRelativeSquares.actual C step u Λ ν hKL Ipos ζ M hM
  change _≤2*((2*S+r*F)+(2*D+r*F)) at hrel
  calc _ ≤ 2*((2*S+r*F)+(2*D+r*F)) := hrel
       _ = 4*((S+D)+r*F) := by ring
       _ ≤ 4*(r*(ENNReal.ofReal C.a*T)+r*F) :=
         mul_le_mul_right (add_le_add (h₀.trans hzero) (le_refl (r*F))) _
       _ = _ := by
         change 4*(r*(ENNReal.ofReal C.a*T)+r*(ENNReal.ofReal (poly C*C.a)*(pricePolynomial C.q⁻¹*T)))=
           4*(r*ENNReal.ofReal C.a*(1+ENNReal.ofReal (poly C)*pricePolynomial C.q⁻¹)*T)
         rw [ENNReal.ofReal_mul (poly_nonneg C)]
         ring
end
end ColdStartV13.V0808DirectScalarAbsorption
#assert_standard_axioms ColdStartV13.V0808DirectScalarAbsorption.actual
#print axioms ColdStartV13.V0808DirectScalarAbsorption.actual


/-! The strict pre-bracket L1 goal for the native direct initial remainder:
the marked time/precision conditional mean stays inside the absolute value;
all costs are on the original unaltered joint tape and the manuscript B_*. -/
namespace ColdStartV13.V0808DirectFromZeroScalar
open Set MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.V0808DirectNativeWindow (Tape Shared)
open ColdStartV13.V0808DirectNativeProject (native window)
open ColdStartV13.V0808DirectPhysicalBorel (perturbation clipped clipClock clipClock_mem perturbation_meas)
open ColdStartV13.V0808DirectTapeFields (render render_meas pertSq)
open ColdStartV13.V0808DirectSharpNativeRay (unweighted inputs inputs_cont)
open ColdStartV13.V0808DirectCurvatureYoung (pair)
open ColdStartV13.V0808DirectScalarAbsorption (base polynomial budget)
open ColdStartV13.V0808DirectLeafAverage (actualAvg)
open ColdStartV13.V0808DirectPhysicalSquarePrice (scoreEnergy deltaEnergy)
open ColdStartV13.V0808DirectLeadingWindow (written)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def remainder (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (y : Tape C) : ℝ :=
  let q := render C Λ ζ y
  pair C (clipClock q.1) (inputs q).2 (perturbation C (clipped q))

private theorem realCost {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (g : A→ℝ) (h0 : ∀ y,0≤g y) (hg : Measurable g)
    (hf : (∫⁻ y,ENNReal.ofReal (g y) ∂μ)≠⊤) :
    Integrable g μ ∧ (∫ y,g y ∂μ)=(∫⁻ y,ENNReal.ofReal (g y) ∂μ).toReal := by
  have hI : Integrable g μ :=
    ⟨hg.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).2 (lt_top_iff_ne_top.mpr hf)⟩
  have h := ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ h0)
  exact ⟨hI,(ENNReal.toReal_ofReal (integral_nonneg h0)).symm.trans (congrArg ENNReal.toReal h)⟩

private theorem add_finite {x y : ℝ≥0∞} (hx : x≠⊤) (hy : y≠⊤) : x+y≠⊤ :=
  ENNReal.add_ne_top.mpr ⟨hx,hy⟩
private theorem poly_finite (C : Data d) : polynomial C≠⊤ := by
  unfold polynomial Data.pricePolynomial
  exact add_finite (by simp)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (add_finite ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp)
        (add_finite (by simp) ENNReal.ofReal_ne_top))
        (add_finite ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)))))

private theorem budget_finite (C : Data d) (step : ℕ) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (hIpos : Ipos≠⊤) :
    budget C step Λ ν Ipos ≠ ⊤ := by
  unfold budget
  exact add_finite (add_finite (add_finite (V0808GainTableMaximumFinite.fin C step Λ ν hKL) hIpos)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

private theorem numeric (p t : ℝ≥0∞) (a : ℝ) (ha:a≤1) (hp:p≠⊤) (ht:t≠⊤) :
    4*(ENNReal.ofReal (1/2:ℝ)*ENNReal.ofReal a*p*t) ≤ ENNReal.ofReal ((2*p.toReal)*t.toReal) := by
  have half : (4:ℝ≥0∞)*ENNReal.ofReal (1/2:ℝ)=2 := by
    rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
  have hh : ENNReal.ofReal a ≤ 1 := ENNReal.ofReal_le_one.mpr ha
  calc
    _ = (4*ENNReal.ofReal (1/2:ℝ))*ENNReal.ofReal a*p*t := by ring
    _ ≤ (2:ℝ≥0∞)*1*p*t := by rw [half]; exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_right hh 2) p) t
    _ = _ := by
      rw [mul_one,ENNReal.ofReal_mul (mul_nonneg (by norm_num) ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_toReal hp,ENNReal.ofReal_toReal ht,ENNReal.ofReal_ofNat]

private theorem money {A:Type*} [MeasurableSpace A] (M:Measure A) (f:A→ℝ≥0∞)
    (hf:Measurable f) (hk:∀y,f y≠⊤) {b:ℝ≥0∞} (hb:b≠⊤) (h: (∫⁻y, f y ∂M)≤32*b) :
    Integrable (fun y=>(f y).toReal) M ∧ (∫y,(f y).toReal ∂M)≤32*b.toReal := by
  have h32 : (32:ℝ≥0∞)*b≠⊤ := ENNReal.mul_ne_top (by simp) hb
  let g := fun y=>(f y).toReal
  have he : (fun y=>ENNReal.ofReal (g y))=f := funext (fun y=> ENNReal.ofReal_toReal (hk y))
  have hn : (∫⁻y, ENNReal.ofReal (g y) ∂M)≠⊤ := by rw [he];exact ne_top_of_le_ne_top h32 h
  obtain ⟨hI,hEq⟩ := realCost M g (fun _=>ENNReal.toReal_nonneg) (ENNReal.measurable_toReal.comp hf) hn
  refine ⟨hI,?_⟩
  change (∫y,g y ∂M)≤_
  rw [hEq,he]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat] using ENNReal.toReal_mono h32 h

private theorem squareCost {A:Type*} [MeasurableSpace A] (M:Measure A) {E':Type*} [NormedAddCommGroup E']
    [MeasurableSpace E'] [BorelSpace E'] (v:A→E') (hv:Measurable v) (w:ℝ) (hw:0≤w)
    (h: (∫⁻y, ENNReal.ofReal (‖v y‖^2) ∂M)≤ENNReal.ofReal w) :
    Integrable (fun y=>‖v y‖^2) M ∧ (∫y,‖v y‖^2 ∂M)≤w := by
  obtain ⟨hI,hEq⟩ := realCost M (fun y=>‖v y‖^2) (fun _=>sq_nonneg _) (hv.norm.pow_const 2)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  refine ⟨hI,?_⟩
  rw [hEq]
  simpa only [ENNReal.toReal_ofReal hw] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private def vec (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (y : Tape C) : X := perturbation C (clipped (render C Λ ζ y))

private theorem vec_meas (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) : Measurable (vec C Λ ζ) := by
  change Measurable ((perturbation C ∘ clipped) ∘ render C Λ ζ)
  exact (perturbation_meas C).comp (render_meas C Λ ζ)

set_option diagnostics true in
private theorem rem_meas (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) : Measurable (remainder C Λ ζ) := by
  let Q := X×(X×X)
  let U : Tape C → ℝ×Q := inputs ∘ render C Λ ζ
  let G : (ℝ×Q)×X → ℝ := fun y=>pair C (clipClock y.1.1) y.1.2 y.2
  let Y : Tape C → (ℝ×Q)×X := fun y=>(U y,vec C Λ ζ y)
  have hU : Measurable U := (inputs_cont (d:=d)).measurable.comp (render_meas C Λ ζ)
  have hG : Measurable G := (V0808DirectBilinearCts.crossed C).measurable
  have hY : Measurable Y := hU.prodMk (vec_meas C Λ ζ)
  change Measurable (G ∘ Y)
  exact hG.comp hY

set_option diagnostics true in
private theorem rem_point (C : Data d) (u:C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (y:Tape C) :
    2*|remainder C Λ ζ y|≤Real.sqrt C.a*((unweighted C Λ ζ y).toReal+‖vec C Λ ζ y‖^2) := by
  let q := render C Λ ζ y
  change 2*|pair C (clipClock q.1) (inputs q).2 (vec C Λ ζ y)| ≤ Real.sqrt C.a*
    ((V0808InitialHEBRootStarTable.star C (clipClock q.1) (inputs q).2).toReal+‖vec C Λ ζ y‖^2)
  exact V0808DirectCurvatureYoung.point C u (clipClock_mem q.1) (inputs q).2 (vec C Λ ζ y)

set_option diagnostics true in
private theorem old_ray (C : Data d) (step : ℕ) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (ζ : Reduction C.p C.H)
    (M : Measure (Tape C)) (hM : Shared C step Λ ζ M) :
    Integrable (fun y=>(unweighted C Λ ζ y).toReal) M ∧
    (∫y,(unweighted C Λ ζ y).toReal ∂M)≤32*(written C step u Λ ζ).toReal := by
  obtain ⟨hB,hU,_,hUn⟩ := V0808DirectSharpNativeRay.actual C step u Λ ν hKL ζ M hM
  have hfin (y : Tape C) : unweighted C Λ ζ y≠⊤ := ENNReal.ofReal_ne_top
  exact money M (unweighted C Λ ζ) hU hfin hB hUn

set_option diagnostics true in
private theorem old_vec (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (M : Measure (Tape C)) (w:ℝ) (hw:0≤w)
    (hPaid : (∫⁻y,pertSq C (render C Λ ζ y) ∂M)≤ENNReal.ofReal w) :
    Integrable (fun y=>‖vec C Λ ζ y‖^2) M ∧ (∫y,‖vec C Λ ζ y‖^2 ∂M)≤w := by
  change (∫⁻y,ENNReal.ofReal (‖vec C Λ ζ y‖^2) ∂M)≤ENNReal.ofReal w at hPaid
  exact squareCost M (vec C Λ ζ) (vec_meas C Λ ζ) w hw hPaid

private theorem preprice (C : Data d) (step : ℕ) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (ζ : Reduction C.p C.H)
    (M : Measure (Tape C)) (hM : Shared C step Λ ζ M) (p t : ℝ) (hp : 0≤p) (ht : 0≤t)
    (hPaid : (∫⁻ y,pertSq C (render C Λ ζ y) ∂M)≤ENNReal.ofReal ((2*p)*t)) :
    Measurable (remainder C Λ ζ) ∧ Integrable (remainder C Λ ζ) M ∧
    (∫y,|remainder C Λ ζ y| ∂M)≤max (2*p) 32*Real.sqrt C.a*(t+(written C step u Λ ζ).toReal) := by
  let G : Tape C→ℝ := fun y=>(unweighted C Λ ζ y).toReal
  let H : Tape C→ℝ := fun y=>‖vec C Λ ζ y‖^2
  let K := (written C step u Λ ζ).toReal
  have hHg := rem_meas C Λ ζ
  obtain ⟨hg,h1⟩ := old_ray C step u Λ ν hKL ζ M hM
  have h2p : 0≤2*p := mul_nonneg (by norm_num) hp
  obtain ⟨hh,h2⟩ := old_vec C Λ ζ M (2*p*t) (mul_nonneg h2p ht) hPaid
  have hDom : ∀ᵐ y ∂M,2*|remainder C Λ ζ y|≤Real.sqrt C.a*(G y+H y) := ae_of_all _ (rem_point C u Λ ζ)
  refine ⟨hHg,?_⟩
  exact V0808DirectYoungL1.scalar M (remainder C Λ ζ) G H
    (Real.sqrt C.a) K t (2*p) (Real.sqrt_nonneg _) ENNReal.toReal_nonneg ht h2p
    hHg.aestronglyMeasurable hg hh hDom h1 h2

/-- Standalone consumer with exactly the genuine integrated original two-energy zero leaf.
No end-to-end completion claim is made until this sole input is supplied. -/
theorem actual (C : Data d) (step : ℕ) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (hIpos : Ipos≠⊤)
    (ζ : Reduction C.p C.H) :
    let S := ∫⁻t in Icc (0:ℝ) (1/2),actualAvg C step Λ (fun _=>scoreEnergy C t Λ ζ 0)
    let D := ∫⁻t in Icc (0:ℝ) (1/2),actualAvg C step Λ (fun _=>deltaEnergy C t Λ ζ 0)
    S+D≤ENNReal.ofReal ((base C)⁻¹^4) →
    let T := (budget C step Λ ν Ipos).toReal
    let K := (written C step u Λ ζ).toReal
    let F := native C Λ ζ (remainder C Λ ζ)
    Measurable (remainder C Λ ζ) ∧ (∃ M : Measure (Tape C),
      Shared C step Λ ζ M ∧ Integrable (remainder C Λ ζ) M) ∧
      Integrable F (window C step) ∧
      (∫ w,|F w| ∂window C step)≤max (2*(polynomial C).toReal) 32*Real.sqrt C.a*(T+K) := by
  intro S D h0 T K F
  obtain ⟨M,hM⟩ := V0808DirectNativeWindow.shared C step Λ ζ
  have hV := V0808DirectScalarAbsorption.actual C step u Λ ν hKL Ipos ζ M hM h0
  have hT := budget_finite C step Λ ν hKL Ipos hIpos
  have hPay := hV.trans (numeric (polynomial C) (budget C step Λ ν Ipos) C.a C.pars.2.1 (poly_finite C) hT)
  obtain ⟨hf,hI,hp⟩ := preprice C step u Λ ν hKL ζ M hM (polynomial C).toReal T ENNReal.toReal_nonneg ENNReal.toReal_nonneg hPay
  obtain ⟨_,hn,hnP⟩ := V0808DirectNativeProject.actual C step Λ ζ M hM (remainder C Λ ζ) hf hI
  exact ⟨hf,⟨M,hM,hI⟩,hn,hnP.trans hp⟩

end
end ColdStartV13.V0808DirectFromZeroScalar
#assert_standard_axioms ColdStartV13.V0808DirectFromZeroScalar.actual
#print axioms ColdStartV13.V0808DirectFromZeroScalar.actual
