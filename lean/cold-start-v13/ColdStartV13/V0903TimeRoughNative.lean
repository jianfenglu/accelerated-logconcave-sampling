import ColdStartV13.V0903TimeRoughMomentum
import ColdStartV13.V0903TimePhysicalKL
import ColdStartV13.VisitTerminalBetaFlatFreshLaw

namespace ColdStartV13.V0903TimeRoughNative
open Real MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open VisitArrayConditioning (Space ArraySpace)
open VisitNativeAncestralDensity (State vol)
open VisitComplementDensity (pairDensity stdDensity_contDiff stdDensity_pos)
open RelativeDeBruijn (densityLaw logRatio)
open scoped MeasureTheory
open V0903TimeScoreCoordinates (mark Domain)
open V0903TimePhysicalKL (fullRead activeMap)
noncomputable section
variable {d m:ℕ} {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "Z" => (S×X)×X
local notation "M" => (X×X)×X

/-- At either true lower receiver, its O score is paid by the old raw
second moment and the explicit independent last Gaussian.  The bound
is only a uniform finite-bracket integrability witness, not a sharp
price in the final projection inequality. -/
theorem actual (μ:Measure S)[IsProbabilityMeasure μ](f:S→ℝ)(lf:μ=densityLaw (vol d (m+1)) f)
    (cf:ContDiff ℝ 2 f)(pf:∀x,0<f x)(im:MemLp (_root_.id:S→S) 2 μ)(η:Fin m→ℝ)(i:Fin m)
    {β:ℝ}(hβ:β^2<1)(D:M→L[ℝ]E)(O:E→L[ℝ]X)(L:X→L[ℝ]E)(ho:∀z,O (D z)=z.2)(col:∀v,D ((0,0),v)=L v)
    (ν:Measure E)[ν.IsAddHaarMeasure](p q:E→ℝ)(cq:ContDiff ℝ 2 q)(pq:∀x,0<q x)
    (dom:Domain («X»:=X) ν p q)(ref:∀y v,fderiv ℝ (log ∘ q) y (L v)= -inner ℝ v (O y)) :
    let σ:=sqrt (1-β^2)
    let γ:=stdGaussian X
    let P:=(μ.prod γ).prod γ
    let T:=D.comp (fullRead (d:=d) η i β)
    P.map T=densityLaw ν p →
      (fun z=>mark (logRatio p q) L (T z))=ᵐ[P] P[(fun z=>O (T z)-σ⁻¹ • z.2)|MeasurableSpace.comap T inferInstance] ∧
      (∫z,‖mark (logRatio p q) L (T z)‖^2 ∂P)≤
        2*β^2*‖activeMap (d:=d) η‖^2*(∫x,‖x‖^2 ∂μ)+2*(σ-σ⁻¹)^2*(∫x,‖x‖^2 ∂γ) := by
  intro σ γ P T law
  let A:=activeMap (d:=d) η
  let F:=pairDensity (E:=X) f
  let G:=pairDensity (E:=X) F
  let m₁:=(vol d (m+1)).prod (volume:Measure X)
  let m₂:=m₁.prod (volume:Measure X)
  let : (vol d (m+1)).IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  let :m₁.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  let :m₂.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  have cF:ContDiff ℝ 2 F:=(cf.comp contDiff_fst).mul (stdDensity_contDiff.comp contDiff_snd)
  have pF(x:S×X):0<F x:=mul_pos (pf _) (stdDensity_pos _)
  have e₁:μ.prod γ=densityLaw m₁ F:=by
    rw [lf];exact VisitTerminalBetaFlatFreshLaw.actual _ f cf.continuous.measurable (fun x=>(pf x).le)
  have e₂:P=densityLaw m₂ G:=by
    dsimp only [P];rw [e₁];exact VisitTerminalBetaFlatFreshLaw.actual _ F cF.continuous.measurable (fun x=>(pF x).le)
  let :IsProbabilityMeasure (densityLaw m₂ G):=e₂ ▸ (inferInstanceAs (IsProbabilityMeasure P))
  have pos:0<σ:=sqrt_pos.mpr (sub_pos.mpr hβ)
  have row(v:X):T (0,σ⁻¹ • v)=L v:=by
    have h:fullRead (d:=d) η i β (0,σ⁻¹ • v)=((0,0),v):=by
      rw [V0903TimePhysicalKL.fullRead_apply]
      change (VisitTerminalFrozenSide.side (VisitTerminalPaddedFrame.ncol η i) 0,
        β • VisitTerminalFrozenSide.slot (VisitTerminalPaddedFrame.act η) 0+σ • (σ⁻¹ • v))=_
      simp only [map_zero,smul_zero,zero_add,smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
      rfl
    exact (congrArg D h).trans (col v)
  have obs(z:Z):O (T z)=β • A z.1.1+σ • z.2:=by rw [show T z=D (fullRead η i β z) from rfl,ho];rfl
  let V:=fun z:Z=>O (T z)-σ⁻¹ • z.2
  have vv(z:Z):V z=β • A z.1.1+(σ-σ⁻¹) • z.2:=by dsimp only [V];rw [obs,sub_smul];abel
  have mA:=((im.continuousLinearMap_comp A).comp_fst γ).comp_fst γ
  have mG:MemLp (fun z:Z=>z.2) 2 P:=(IsGaussian.memLp_id γ 2 (by norm_num)).comp_snd _
  have mV:MemLp V 2 P:=((mA.const_smul β).add (mG.const_smul (σ-σ⁻¹))).ae_eq (ae_of_all _ fun z=>(vv z).symm)
  have r:=V0903TimeRoughMomentum.actual m₂ ν F (cF.differentiable (by norm_num)) pF p q dom.2.1 dom.1 cq pq
    T L O σ row ref (e₂ ▸ law) (dom.2.2.2.1 L) (dom.2.2.2.2 O) (e₂ ▸ mV)
  refine ⟨?_,?_⟩
  · rw [e₂];exact r.1
  have cost:=r.2
  change _≤∫z,‖V z‖^2 ∂densityLaw m₂ G at cost
  rw [←e₂] at cost
  apply cost.trans
  let H:=fun z:Z=>2*β^2*‖A‖^2*‖z.1.1‖^2+2*(σ-σ⁻¹)^2*‖z.2‖^2
  have ix:Integrable (fun z:Z=>‖z.1.1‖^2) P:=((im.comp_fst γ).comp_fst γ).integrable_norm_pow'
  have ig:Integrable (fun z:Z=>‖z.2‖^2) P:=mG.integrable_norm_pow'
  have hH:Integrable H P:=(ix.const_mul _).add (ig.const_mul _)
  calc
    _≤∫z,H z ∂P:=by
      apply integral_mono mV.integrable_norm_pow' hH
      intro z
      change ‖V z‖^2≤H z
      rw [vv]
      have x:‖A z.1.1‖^2≤‖A‖^2*‖z.1.1‖^2:=by
        rw [←mul_pow];exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
      have addSq(u v:X):‖u+v‖^2≤2*(‖u‖^2+‖v‖^2):=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans (by nlinarith [sq_nonneg (‖u‖-‖v‖)])
      apply (addSq _ _).trans
      simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,H]
      nlinarith only [mul_le_mul_of_nonneg_left x (sq_nonneg β)]
    _=_:=by
      dsimp only [H];rw [integral_add (ix.const_mul _) (ig.const_mul _),integral_const_mul,integral_const_mul]
      change 2*β^2*‖A‖^2*(∫z:(S×X)×X,‖z.1.1‖^2 ∂(μ.prod γ).prod γ)+2*(σ-σ⁻¹)^2*(∫z:(S×X)×X,‖z.2‖^2 ∂(μ.prod γ).prod γ)=_
      rw [integral_fun_fst (fun w:S×X=>‖w.1‖^2),integral_fun_fst (fun w:S=>‖w‖^2),integral_fun_snd (fun w:X=>‖w‖^2)]
      simp [A]
end
end ColdStartV13.V0903TimeRoughNative
#assert_standard_axioms ColdStartV13.V0903TimeRoughNative.actual
