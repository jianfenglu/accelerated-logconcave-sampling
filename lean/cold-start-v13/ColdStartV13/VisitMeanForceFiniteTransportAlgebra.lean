import ColdStartV13.KineticGaussianTransport
import ColdStartV13.KineticVarianceModulus
import ColdStartV13.VisitMeanForceRawCouplingLift
import Mathlib.Probability.Kernel.Composition.MeasureComp

namespace ColdStartV13.VisitMeanForceKernelNonexpansion
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.TransportFromLSI ColdStartV13.QuadraticDualityBridge ColdStartV13.QuadraticTransportDuality
open scoped ENNReal BoundedContinuousFunction ProbabilityTheory
open private map_first_joint from ColdStartV13.VisitMeanForceRawCouplingLift
noncomputable section

variable {A E : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact mixture bound for center-kernel costs, with no jointly measurable
selection of a coupling in each fibre. Same Kantorovich test is integrated
against both original marginal kernels. -/
theorem mixture (μ : Measure A) [IsProbabilityMeasure μ]
    (χ κ : Kernel A E) [IsMarkovKernel χ] [IsMarkovKernel κ]
    (hP : MemLp id 2 (μ ⊗ₘ χ).snd) (hR : MemLp id 2 (μ ⊗ₘ κ).snd)
    (D : A→ℝ) (hD : ∀ a,0≤D a) (hDI : Integrable D μ)
    (hLocal : ∀a,primalHalfW2Sq (χ a) (κ a)≤ENNReal.ofReal (D a)) :
    primalHalfW2Sq (μ ⊗ₘ χ).snd (μ ⊗ₘ κ).snd≤ENNReal.ofReal (∫ x,D x ∂μ) := by
  classical
  rw [quadratic_Kantorovich_duality _ _ hP hR,dualHalfW2Sq]
  refine iSup_le fun a=>?_
  let f := a.1.1
  let g := a.1.2
  have hFI (j : E →ᵇ ℝ) (ζ : Kernel A E) [IsMarkovKernel ζ] :
      Integrable (fun x=>∫ z,j z ∂(ζ x)) μ := by
    have hM : StronglyMeasurable (fun x=>∫ z,j z ∂(ζ x)) :=
      j.continuous.stronglyMeasurable.integral_kernel
    refine Integrable.of_bound hM.aestronglyMeasurable ‖j‖ (ae_of_all _ (fun x=>?_))
    apply (norm_integral_le_integral_norm _).trans
    have hi : Integrable (fun z=>‖j z‖) (ζ x) := Integrable.of_bound
      j.continuous.norm.aestronglyMeasurable ‖j‖ (ae_of_all _ (fun y=>by
        simpa only [norm_norm] using j.norm_coe_le_norm y))
    simpa only [integral_const,probReal_univ,one_smul] using
      (integral_mono hi (integrable_const ‖j‖) fun z=>j.norm_coe_le_norm z)
  have hInt (j : E →ᵇ ℝ) (ζ : Kernel A E) [IsMarkovKernel ζ] :
      (∫ x,(∫ z,j z ∂(ζ x)) ∂μ)=∫ z,j z ∂(μ ⊗ₘ ζ).snd := by
    rw [Measure.snd,integral_map measurable_snd.aemeasurable j.continuous.aestronglyMeasurable]
    have hi : Integrable (fun z : A×E=>j z.2) (μ ⊗ₘ ζ) := Integrable.of_bound
      (j.continuous.measurable.comp measurable_snd).aestronglyMeasurable ‖j‖
      (ae_of_all _ (fun z=>j.norm_coe_le_norm z.2))
    exact (Measure.integral_compProd hi).symm
  change ENNReal.ofReal ((∫ y,g y ∂(μ ⊗ₘ χ).snd)-(∫ y,f y ∂(μ ⊗ₘ κ).snd))≤_
  rw [←hInt g χ,←hInt f κ,←integral_sub (hFI g χ) (hFI f κ)]
  apply ENNReal.ofReal_le_ofReal
  apply integral_mono ((hFI g χ).sub (hFI f κ)) hDI
  intro x
  have h := le_iSup (fun w : {w : (E →ᵇ ℝ)×(E →ᵇ ℝ) // AdmissiblePair w.1 w.2} =>
    ENNReal.ofReal ((∫ y,w.1.2 y ∂(χ x))-(∫ y,w.1.1 y ∂(κ x)))) a
  exact (ENNReal.ofReal_le_ofReal_iff (hD x)).mp
    (h.trans ((dualHalfW2Sq_le_primalHalfW2Sq (χ x) (κ x)).trans (hLocal x)))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem project_comp {D : Type*} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (K : Kernel A E) [IsMarkovKernel K]
    {F : D→A} (hF : Measurable F) :
    (μ ⊗ₘ K.comap F hF).snd=K ∘ₘ (μ.map F) := by
  let H := fun z:D×E=>(F z.1,z.2)
  have hH : Measurable H := (hF.comp measurable_fst).prodMk measurable_snd
  calc
    _ = ((μ ⊗ₘ K.comap F hF).map H).snd := (Measure.map_map measurable_snd hH).symm
    _ = ((μ.map F) ⊗ₘ K).snd := congrArg Measure.snd (map_first_joint μ K hF)
    _ = _ := Measure.snd_compProd _ _

/-- Composition of the proved pointwise nonexpansive physical center
channel with any pair of original earlier-center laws. Uses the true
quadratic infimum and no selector of optimal couplings. -/
theorem nonexpansive (K : Kernel E E) [IsMarkovKernel K]
    (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hP : MemLp id 2 (K ∘ₘ p)) (hQ : MemLp id 2 (K ∘ₘ q))
    (hK : ∀x y,primalHalfW2Sq (K x) (K y)≤ENNReal.ofReal (halfQuadraticCost x y)) :
    primalHalfW2Sq (K ∘ₘ p) (K ∘ₘ q)≤primalHalfW2Sq p q := by
  classical
  change _≤⨅ (γ : {γ : Measure (E×E) // γ.fst=p ∧ γ.snd=q}),
    ∫⁻ z,ENNReal.ofReal (halfQuadraticCost z.1 z.2) ∂γ.1
  apply le_iInf
  intro γ
  let D := fun z : E×E=>halfQuadraticCost z.1 z.2
  change _≤(∫⁻ z,ENNReal.ofReal (D z) ∂γ.1)
  by_cases hfin : (∫⁻ z,ENNReal.ofReal (D z) ∂γ.1) = ⊤
  · rw [hfin]
    exact le_top
  let : IsProbabilityMeasure γ.1 := ⟨by rw [←Measure.fst_univ,γ.2.1,measure_univ]⟩
  have hD : ∀z,0≤D z := by intro z; unfold D halfQuadraticCost; positivity
  have hDm : Measurable D := by unfold D halfQuadraticCost; fun_prop
  have hDI : Integrable D γ.1 :=
    (lintegral_ofReal_ne_top_iff_integrable hDm.aestronglyMeasurable (ae_of_all _ hD)).mp hfin
  let K₀ : Kernel (E×E) E := K.comap Prod.fst measurable_fst
  let K₁ : Kernel (E×E) E := K.comap Prod.snd measurable_snd
  have h₀ : (γ.1 ⊗ₘ K₀).snd=K ∘ₘ p := by
    exact (project_comp γ.1 K measurable_fst).trans
      (congrArg (fun μ : Measure E=>K ∘ₘ μ) γ.2.1)
  have h₁ : (γ.1 ⊗ₘ K₁).snd=K ∘ₘ q := by
    exact (project_comp γ.1 K measurable_snd).trans
      (congrArg (fun μ : Measure E=>K ∘ₘ μ) γ.2.2)
  have hM := mixture γ.1 K₀ K₁ (h₀.symm ▸ hP) (h₁.symm ▸ hQ) D hD hDI (fun z=>hK z.1 z.2)
  rw [h₀,h₁,ofReal_integral_eq_lintegral_ofReal hDI (ae_of_all _ hD)] at hM
  exact hM

#print axioms mixture
#print axioms nonexpansive
end
end ColdStartV13.VisitMeanForceKernelNonexpansion

namespace ColdStartV13.VisitMeanForceCenterGlue
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.TransportFromLSI ColdStartV13.KineticVariancePlan
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/- Young's inequality in the squared center transport cost. The
small parameter can be chosen as the reciprocal of the depth, so
the iterated deterministic error is polynomial rather than exponential. -/
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem young {η : ℝ} (hη : 0<η) (x y z : E) :
    halfQuadraticCost x z ≤ (1+η)*halfQuadraticCost x y+
      (1+η⁻¹)*halfQuadraticCost y z := by
  let a := ‖x-y‖
  let b := ‖y-z‖
  have hN : ‖x-z‖≤a+b := by
    rw [show x-z=(x-y)+(y-z) by abel]
    exact norm_add_le _ _
  have hN₂ := pow_le_pow_left₀ (norm_nonneg _) hN (2:ℕ)
  have hS : (1+η)*a^2+(1+η⁻¹)*b^2-(a+b)^2=(η*a-b)^2/η := by
    field_simp [hη.ne']
    ring
  have hN₃ := hN₂.trans (show (a+b)^2≤(1+η)*a^2+(1+η⁻¹)*b^2 by
    linarith only [hS,div_nonneg (sq_nonneg (η*a-b)) hη.le])
  unfold halfQuadraticCost
  change ‖x-z‖^2/2≤(1+η)*(a^2/2)+(1+η⁻¹)*(b^2/2)
  linarith only [hN₃]

/-- Stitch two exact centre couplings at their common actual law.
No independence of the two centre differences is assumed. -/
theorem plan (π ρ : Measure (E×E)) [IsProbabilityMeasure π] [IsProbabilityMeasure ρ]
    (hlink : π.snd=ρ.fst) {η : ℝ} (hη : 0<η) :
    primalHalfW2Sq π.fst ρ.snd≤
      ENNReal.ofReal (1+η)*planCost π+ENNReal.ofReal (1+η⁻¹)*planCost ρ := by
  obtain ⟨γ,h₀,hRef,h₁⟩ := VisitMeanForceRawCouplingLift.actual π Prod.snd measurable_snd ρ hlink.symm
  let G : (E×E)×E→E×E := fun w=>(w.1.1,w.2)
  let H : (E×E)×E→E×E := fun w=>(w.1.2,w.2)
  let D : E×E→ℝ≥0∞ := fun z=>ENNReal.ofReal (halfQuadraticCost z.1 z.2)
  have hG : Measurable G := by unfold G; fun_prop
  have hH : Measurable H := by unfold H; fun_prop
  have hD : Measurable D := by unfold D halfQuadraticCost; fun_prop
  have hfst : (γ.map G).fst=π.fst := by
    change (γ.map G).map Prod.fst=π.map Prod.fst
    rw [Measure.map_map measurable_fst hG]
    change γ.map (Prod.fst ∘ Prod.fst)=π.map Prod.fst
    rw [←Measure.map_map measurable_fst measurable_fst]
    exact congrArg (fun M : Measure (E×E)=>M.map Prod.fst) h₀
  have hsnd : (γ.map G).snd=ρ.snd := by
    change (γ.map G).map Prod.snd=ρ.map Prod.snd
    rw [Measure.map_map measurable_snd hG]
    exact hRef
  refine (iInf_le _ ⟨γ.map G,hfst,hsnd⟩).trans ?_
  change (∫⁻ z,D z ∂(γ.map G))≤_
  rw [lintegral_map hD hG]
  have hη₀ : 0≤1+η := by positivity
  have hη₁ : 0≤1+η⁻¹ := by positivity
  calc
    _ ≤ ∫⁻ w,ENNReal.ofReal (1+η)*D w.1+ENNReal.ofReal (1+η⁻¹)*D (H w) ∂γ := by
      apply lintegral_mono
      intro w
      have hA : 0≤halfQuadraticCost w.1.1 w.1.2 := by unfold halfQuadraticCost; positivity
      have hB : 0≤halfQuadraticCost w.1.2 w.2 := by unfold halfQuadraticCost; positivity
      dsimp only [D,G,H]
      rw [←ENNReal.ofReal_mul hη₀,←ENNReal.ofReal_mul hη₁,
        ←ENNReal.ofReal_add (mul_nonneg hη₀ hA) (mul_nonneg hη₁ hB)]
      exact ENNReal.ofReal_le_ofReal (young hη w.1.1 w.1.2 w.2)
    _ = ENNReal.ofReal (1+η)*(∫⁻ w,D w.1 ∂γ)+ENNReal.ofReal (1+η⁻¹)*(∫⁻ w,D (H w) ∂γ) := by
      let U := fun w : (E×E)×E=>D w.1
      let V := fun w : (E×E)×E=>D (H w)
      let A := ENNReal.ofReal (1+η)
      let B := ENNReal.ofReal (1+η⁻¹)
      have hU : Measurable U := hD.comp measurable_fst
      have hV : Measurable V := hD.comp hH
      change (∫⁻ w,A*U w+B*V w ∂γ)=A*(∫⁻ w,U w ∂γ)+B*(∫⁻ w,V w ∂γ)
      calc
        _=(∫⁻ w,A*U w ∂γ)+(∫⁻ w,B*V w ∂γ) := lintegral_add_left (hU.const_mul A) _
        _=_ := congrArg₂ (·+·) (lintegral_const_mul A hU) (lintegral_const_mul B hV)
    _ = _ := by
      have hπ : (∫⁻ w,D w.1 ∂γ)=planCost π := by
        have h := lintegral_map hD measurable_fst (μ:=γ)
        change (∫⁻ w,D w ∂γ.fst)=(∫⁻ w,D w.1 ∂γ) at h
        rw [h₀] at h
        exact h.symm
      have hρ : (∫⁻ w,D (H w) ∂γ)=planCost ρ := by
        have h := lintegral_map hD hH (μ:=γ)
        rw [h₁] at h
        exact h.symm
      rw [hπ,hρ]

theorem young_triangle (p q r : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure r]
    {η : ℝ} (hη : 0<η) :
    primalHalfW2Sq p r≤ENNReal.ofReal (1+η)*primalHalfW2Sq p q+
        ENNReal.ofReal (1+η⁻¹)*primalHalfW2Sq q r := by
  conv_rhs => unfold primalHalfW2Sq
  rw [ENNReal.mul_iInf_of_ne (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.mul_iInf_of_ne (by positivity) ENNReal.ofReal_ne_top,ENNReal.iInf_add]
  apply le_iInf
  intro π
  rw [ENNReal.add_iInf]
  apply le_iInf
  intro ρ
  let : IsProbabilityMeasure π.1 := ⟨by rw [←Measure.fst_univ,π.2.1,measure_univ]⟩
  let : IsProbabilityMeasure ρ.1 := ⟨by rw [←Measure.snd_univ,ρ.2.2,measure_univ]⟩
  have h := plan π.1 ρ.1 (π.2.2.trans ρ.2.1.symm) hη
  rwa [π.2.1,ρ.2.2] at h

#print axioms young
#print axioms plan
#print axioms young_triangle
end
end ColdStartV13.VisitMeanForceCenterGlue

namespace ColdStartV13.VisitMeanForceFiniteCenterPrice
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.TransportFromLSI
open ColdStartV13.VisitMeanForceCenterGlue ColdStartV13.VisitMeanForceKernelNonexpansion
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- One step of the actual fitted versus exact center law comparison.
Each local comparison is of kernels at the same entering center.
Only the exact kernel must be nonexpansive in the entering center. -/
theorem step (S K : Kernel E E) [IsMarkovKernel S] [IsMarkovKernel K]
    (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hS : MemLp id 2 (S ∘ₘ p)) (hKp : MemLp id 2 (K ∘ₘ p)) (hKq : MemLp id 2 (K ∘ₘ q))
    {e η : ℝ} (he : 0≤e) (hη : 0<η)
    (hLocal : ∀x,primalHalfW2Sq (S x) (K x)≤ENNReal.ofReal e)
    (nonexp : ∀x y,primalHalfW2Sq (K x) (K y)≤ENNReal.ofReal (halfQuadraticCost x y)) :
    primalHalfW2Sq (S ∘ₘ p) (K ∘ₘ q)≤
      ENNReal.ofReal (1+η)*primalHalfW2Sq p q+ENNReal.ofReal (1+η⁻¹)*ENNReal.ofReal e := by
  have hS' : MemLp id 2 (p ⊗ₘ S).snd := by rwa [Measure.snd_compProd]
  have hKp' : MemLp id 2 (p ⊗ₘ K).snd := by rwa [Measure.snd_compProd]
  have hfit := mixture p S K hS' hKp' (fun _=>e) (fun _=>he) (integrable_const e) hLocal
  rw [Measure.snd_compProd,Measure.snd_compProd,integral_const,probReal_univ,one_smul] at hfit
  have hprop := nonexpansive K p q hKp hKq nonexp
  have hg := young_triangle (S ∘ₘ p) (K ∘ₘ p) (K ∘ₘ q) (inv_pos.mpr hη)
  rw [inv_inv] at hg
  calc
    _ ≤ ENNReal.ofReal (1+η⁻¹)*primalHalfW2Sq (S ∘ₘ p) (K ∘ₘ p)+
      ENNReal.ofReal (1+η)*primalHalfW2Sq (K ∘ₘ p) (K ∘ₘ q) := hg
    _ ≤ ENNReal.ofReal (1+η⁻¹)*ENNReal.ofReal e+
      ENNReal.ofReal (1+η)*primalHalfW2Sq p q :=
        add_le_add (mul_le_mul' le_rfl hfit) (mul_le_mul' le_rfl hprop)
    _ = _ := add_comm _ _

/-- The finite accumulation inequality used after fitting each actual
fresh Gaussian local cube. With η=1/height the factor (1+η)^height is
bounded by e, so negligible root and local RMS errors are not blown up
exponentially in the number of physical clocks. -/
theorem accumulate (W : ℕ→ℝ≥0∞) (e R : ℝ≥0∞) {η : ℝ} (hη : 0<η)
    (h₀ : W 0≤R)
    (hStep : ∀ n,W (n+1)≤ENNReal.ofReal (1+η)*W n+ENNReal.ofReal (1+η⁻¹)*e) :
    ∀ n,W n≤(ENNReal.ofReal (1+η))^n*(R+(n:ℝ≥0∞)*ENNReal.ofReal (1+η⁻¹)*e) := by
  let a := ENNReal.ofReal (1+η)
  let b := ENNReal.ofReal (1+η⁻¹)*e
  have ha' : 1≤a := by
    change 1≤ENNReal.ofReal (1+η)
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hη])
  have hs : ∀ n,W n≤a^n*(R+(n:ℝ≥0∞)*b) := by
    intro n
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      have hB : b≤a^(n+1)*b := calc
        b=1*b := (one_mul b).symm
        _≤_ := mul_le_mul' (one_le_pow₀ ha') le_rfl
      calc
        _≤a*W n+b := hStep n
        _≤a*(a^n*(R+(n:ℝ≥0∞)*b))+a^(n+1)*b := add_le_add (mul_le_mul' le_rfl ih) hB
        _=a^(n+1)*(R+((n+1:ℕ):ℝ≥0∞)*b) := by rw [Nat.cast_add,Nat.cast_one,pow_succ]; ring
  intro n
  simpa only [a,b,mul_assoc] using hs n

#print axioms step
#print axioms accumulate
end
end ColdStartV13.VisitMeanForceFiniteCenterPrice
