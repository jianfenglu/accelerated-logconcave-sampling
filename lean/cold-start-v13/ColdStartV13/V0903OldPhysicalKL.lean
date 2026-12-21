import ColdStartV13.V0903PhysicalD2
import ColdStartV13.VisitTerminalSourceEntropyFinite
import ColdStartV13.VisitTerminalFirstProjectionReference
import ColdStartV13.VisitObservedGaussianLower
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0903OldPhysicalKL
open MeasureTheory ProbabilityTheory InformationTheory Real WithLp InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeAncestralDensity (State vol)
open ColdStartV13.VisitTerminalPaddedFrame (C act ncol dirs)
open ColdStartV13.VisitTerminalFrozenSide (Z slot side)
open ColdStartV13.VisitTerminalBPPaddedMomentum (New)
open ColdStartV13.VisitTerminalBetaFullNativeB0Law (pack)
open ColdStartV13.VisitTerminalComplementLift (twoLift twoLift_isometry lift)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity stdDensity_pos stdDensity_contDiff)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.ExponentialSquareMoment (HasMoment map_lipschitz)
open ColdStartV13.ComparisonMomentStep (std_hasMoment prod_hasMoment)
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEquation (density)
open scoped ENNReal
noncomputable section

theorem finite_packed {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (prior : Measure X) [IsProbabilityMeasure prior]
    (P : Measure (X×E)) [IsProbabilityMeasure P] (hm : HasMoment P) {s : ℝ} (hs : 0<s)
    (f : X×E→ℝ) (hP : P=densityLaw ((volume : Measure X).prod (volume : Measure E)) f)
    (hf : TameRatio f 1) (hf₀ : ∀z,0<f z) :
    klDiv P ((heatLaw prior s).prod (stdGaussian E))≠⊤ := by
  let Q := (heatLaw prior s).prod (stdGaussian E)
  let M := (volume : Measure X).prod (volume : Measure E)
  let g := pairDensity (E:=E) (density prior s)
  let : IsProbabilityMeasure (heatLaw prior s) := HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  obtain ⟨hc,hpos⟩ := HeatEquation.gaussian_density_contDiff_pos prior hs
  have hQ : Q=densityLaw M g := by
    dsimp [Q,M,g]
    rw [HeatTail.heatLaw_eq_densityLaw prior hs]
    exact VisitComplementDensity.densityLaw_prod_stdGaussian _ hc.continuous.measurable (fun x=>(hpos x).le)
  let : IsProbabilityMeasure (densityLaw M f) := hP ▸ (inferInstanceAs (IsProbabilityMeasure P))
  let : IsProbabilityMeasure (densityLaw M g) := hQ ▸ (inferInstanceAs (IsProbabilityMeasure Q))
  obtain ⟨hf',C,_,c,_,_,hC,_,hc₀,_,_,up,_,_⟩ := hf
  have hUp (z) : f z≤C := (up z).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₀.le) (sq_nonneg ‖z‖))) hC.le)
  obtain ⟨D,b,hD,hb,lo⟩ := VisitObservedGaussianLower.gaussian_lower prior hs
  let G := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E
  have hG : 0<G := by dsimp [G]; positivity
  have hLo (z : X×E) : D*G*exp (-(b+1/2)*‖z‖^2)≤g z := by
    have h0 : ‖z.1‖^2≤‖z‖^2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_left ..) 2
    have h1 : ‖z.2‖^2≤‖z‖^2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) 2
    change _≤density prior s z.1*(G*exp (-‖z.2‖^2/2))
    calc
      _≤D*G*exp (-b*‖z.1‖^2+(-‖z.2‖^2/2)) := mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left h0 hb.le,h1])) (mul_nonneg hD.le hG.le)
      _=(D*exp (-b*‖z.1‖^2))*(G*exp (-‖z.2‖^2/2)) := by rw [exp_add]; ring
      _≤_ := mul_le_mul_of_nonneg_right (lo _) (by positivity)
  rw [show (heatLaw prior s).prod (stdGaussian E)=densityLaw M g from hQ,hP]
  exact VisitTerminalSourceEntropyFinite.of_bounds M f g hf'.continuous
    ((hc.continuous.comp continuous_fst).mul (stdDensity_contDiff.continuous.comp continuous_snd))
    hf₀ (fun z=>mul_pos (hpos _) (stdDensity_pos _)) (hP ▸ hm) (mul_pos hD hG)
    (show 0≤b+1/2 by positivity) hUp hLo

/-- The original D₂ old finite-KL premise follows from the same loose tame
upper chart and square-exponential moment as the diagonal row theorem.
The two retained modes really are independent standard Gaussians under the
reference, by isometry of their literal row pair. -/
theorem actual {m d : ℕ} (μ : Measure (State d (m+1))) [IsProbabilityMeasure μ] (hm : HasMoment μ)
    (f : State d (m+1)→ℝ) (hμ : μ=densityLaw (vol d (m+1)) f)
    (hf : ContDiff ℝ 2 f) (hf₀ : ∀x,0<f x) (ht : TameRatio f 1)
    (prior : Measure (Space d)) [IsProbabilityMeasure prior] {r : ℝ} (hr : 0<r)
    (η : Fin m→ℝ) (i : Fin m) (hη : ∑j,(η j)^2≤1/128) :
    let X := Space d
    let γ := stdGaussian X
    let P := μ.prod γ
    let n := ncol η i
    let e := act η
    klDiv (P.map (fun z=>(side n z,slot e z))) (((heatLaw prior (r^2)).prod γ).prod γ)≠⊤ := by
  intro X γ P n e
  let : (vol d (m+1)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let K := pack m d
  let B := P.map K
  let : IsProbabilityMeasure B := (Measure.isProbabilityMeasure_map_iff K.continuous.measurable.aemeasurable).2 inferInstance
  obtain ⟨_,g,hB,_,gpos,hg⟩ := VisitTerminalBetaFullNativeB0Law.actual (vol d (m+1)) μ f hμ hf hf₀ ht
  have Bm : HasMoment B := map_lipschitz K.toContinuousLinearMap.lipschitzWith (prod_hasMoment hm std_hasMoment)
  let prior' := heatLaw prior (r^2)
  let : IsProbabilityMeasure prior' := HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  have hfin := finite_packed prior B Bm (sq_pos_of_pos hr) g hB hg gpos
  let W := fun z : X×New m d=>((z.1,(lift (J:=Fin d) n).adjoint z.2),(lift (J:=Fin d) e).adjoint z.2)
  have mW : Measurable W := by dsimp [W]; fun_prop
  have eq : W ∘ K=fun z=>(side n z,slot e z) := by
    funext z
    change ((z.1.1,(lift (J:=Fin d) n).adjoint (K z).2),(lift (J:=Fin d) e).adjoint (K z).2)=_
    have row (u : C m) : (lift (J:=Fin d) u).adjoint (K z).2=slot u z :=
      VisitTerminalBetaPaddedFreshRows.actual u z
    exact Prod.ext (Prod.ext rfl (row n)) (row e)
  obtain ⟨he,_,_,_,hen,hn,_,_⟩ := dirs η i hη
  let Q := twoLift (J:=Fin d) n e
  have hQ := twoLift_isometry (J:=Fin d) n e hn he ((real_inner_comm e n).trans hen)
  let B₁ := VisitTerminalFirstProjectionReference.read (Y:=X) Q hQ
  let U := fun z : (X×(X×X))×VisitComplementCoordinates.Complement Q=>((z.1.1,z.1.2.1),z.1.2.2)
  have mU : Measurable U := by dsimp [U]; fun_prop
  have adj (z : New m d) : (Q.adjoint z).ofLp=((lift (J:=Fin d) n).adjoint z,(lift (J:=Fin d) e).adjoint z) := by
    have h : Q.adjoint z=toLp 2 ((lift (J:=Fin d) n).adjoint z,(lift (J:=Fin d) e).adjoint z) := by
      apply ext_inner_left ℝ
      intro v
      rw [Q.adjoint_inner_right]
      change inner ℝ (lift n v.ofLp.1+lift e v.ofLp.2) z=_
      rw [inner_add_left,←(lift (J:=Fin d) n).adjoint_inner_right v.ofLp.1 z,
        ←(lift (J:=Fin d) e).adjoint_inner_right v.ofLp.2 z]
      rfl
    rw [h,WithLp.ofLp_toLp]
  have hW : U ∘ B₁=W := by
    funext z
    change ((z.1,(Q.adjoint z.2).ofLp.1),(Q.adjoint z.2).ofLp.2)=_
    rw [adj]
  have eRef : (prior'.prod (stdGaussian (New m d))).map W=(prior'.prod γ).prod γ := by
    rw [←hW,←Measure.map_map mU B₁.measurable,VisitTerminalFirstProjectionReference.actual prior' Q hQ]
    let D := stdGaussian (VisitComplementCoordinates.Complement Q)
    let A : X×(X×X)≃ᵐ(X×X)×X := MeasurableEquiv.prodAssoc.symm
    change ((prior'.prod (γ.prod γ)).prod D).map (A ∘ Prod.fst)=_
    rw [←Measure.map_map A.measurable measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
    exact (measurePreserving_prodAssoc prior' γ γ).symm.map_eq
  have hp := klDiv_map_le B (prior'.prod (stdGaussian (New m d))) mW
  change klDiv ((P.map K).map W) _≤_ at hp
  rw [Measure.map_map mW K.continuous.measurable,eq,eRef] at hp
  exact ne_of_lt (hp.trans_lt hfin.lt_top)

/-- D₂ precision identity after the actual post-chart law and original
heat target are substituted. The only old-law regularity is the genuine
chart density and its square-exponential moment. -/
theorem source {m d : ℕ} [Nonempty (Fin d)] (μ : Measure (State d (m+1))) [IsProbabilityMeasure μ]
    (hm : HasMoment μ) (f : State d (m+1)→ℝ) (hμ : μ=densityLaw (vol d (m+1)) f)
    (hf : ContDiff ℝ 2 f) (hf₀ : ∀x,0<f x) (ht : TameRatio f 1)
    (prior : Measure (Space d)) [IsProbabilityMeasure prior] (η : Fin m→ℝ) (i : Fin m)
    (hη : ∑j,(η j)^2≤1/128) {r c : ℝ} (hr : 0<r) (hc : 0≤c) (hsc : r^2+c^2=1)
    {p : ℝ} (hp : 0<p) :
    let X := Space d
    let n := ncol η i
    let e := act η
    let γ := stdGaussian X
    let B := μ.prod γ
    let P := (B.map (pack m d)).prod γ
    let b := VisitTerminalRankLift.gain p
    let R := fun t=>VisitTerminalBetaFlatWeakFrame.read (Y:=X) (J:=Fin d) n
      (VisitTerminalBetaRowNormal.betaPath e 0 t)
    let K := fun t=>(klDiv (P.map (R t)) (((heatLaw prior (r^2)).prod γ).prod γ)).toReal
    let J := fun t=>(klDiv (P.map (VisitTerminalBetaPhysicalKeepRead.after c ∘ R t))
      ((heatLaw prior 1).prod γ)).toReal
    let w₀ := V0903ShearDefect.momentum B (side n) (slot e) b
    let wₓ := V0903ShearDefect.momentum B (V0903PhysicalD2.shear c ∘ side n) (slot e) b
    DifferentiableAt ℝ ((K-J) ∘ VisitTerminalRankLift.gain) p ∧ 2*(1+p)^2*deriv ((K-J) ∘ VisitTerminalRankLift.gain) p =
      b⁻¹^2*(∫z,‖w₀ z-wₓ z‖^2 ∂B.prod γ) :=
  V0903PhysicalD2.actual μ prior (ncol η i) (act η) (dirs η i hη).1 hc hsc
    (actual μ hm f hμ hf hf₀ ht prior hr η i hη) hp

end
end ColdStartV13.V0903OldPhysicalKL
#print axioms ColdStartV13.V0903OldPhysicalKL.actual

#print axioms ColdStartV13.V0903OldPhysicalKL.source

#assert_standard_axioms ColdStartV13.V0903OldPhysicalKL.finite_packed
#assert_standard_axioms ColdStartV13.V0903OldPhysicalKL.actual
#assert_standard_axioms ColdStartV13.V0903OldPhysicalKL.source
