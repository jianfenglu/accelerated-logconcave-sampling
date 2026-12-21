
import ColdStartV13.ClockActualHstarSurvivalTable
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Primitive-parameter measurability for the actual scalar K_j in the
survival supremum. The retained projection, the attenuation, the conditional
input prior and the numerical observation path may all vary jointly. -/
namespace ColdStartV13.ClockActualPathLengthMeasurable
open MeasureTheory ProbabilityTheory Real Set Filter InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitFullArraySpareDerivative
open ColdStartV13.VisitParametricRetainedMap ColdStartV13.VisitPhysicalSourceKernels
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitActualSpareFibreEntropy
open ColdStartV13.VisitActualSpareHistoryInterval ColdStartV13.VisitSourceSpareScoreProjection
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.VisitActualPathPriceExternal ColdStartV13.VisitActualPriceFrame
open ColdStartV13.VisitActualPathHessianPrice ColdStartV13.VisitPositionHessianRoot
open ColdStartV13.OuterTableColumns ColdStartV13.ClockActualSurvivalRows
open scoped ENNReal ProbabilityTheory ContDiff
noncomputable section
variable {H I Y T : Type*} [MeasurableSpace H] [Fintype I] [Fintype T]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => V I
local notation "γ" => stdGaussian X

theorem actual_parametric_retained (P : Kernel H X) [IsMarkovKernel P]
    (J : H→X→L[ℝ]Y) (hJ : Measurable (fun q : H×X => J q.1 q.2))
    (hJT : Measurable (fun q : H×Y => (J q.1).adjoint q.2))
    (b : H→ℝ) (hb : Measurable b) :
    ∃ N : Kernel H Y,IsMarkovKernel N ∧ ∀ h,N h=(sourceRetainedJoint (P h) (J h) (b h)).fst := by
  let Γ := stdGaussian Y
  let K := (P.prod (Kernel.const H γ)).prod (Kernel.const H Γ)
  let f := fun z : H×((X×X)×Y) => replaceProjection (J z.1)
    (b z.1 • z.2.1.1+√(1-(b z.1)^2) • z.2.1.2) z.2.2
  let proj : H×((X×X)×Y) → H×Y := fun z => (z.1,z.2.2)
  have hproj : Measurable proj := measurable_fst.prodMk measurable_snd.snd
  have h1 : Measurable (fun z : H×((X×X)×Y) => (J z.1).adjoint z.2.2) := by
    change Measurable ((fun q : H×Y => (J q.1).adjoint q.2) ∘ proj)
    exact hJT.comp hproj
  have h2 : Measurable (fun z : H×((X×X)×Y) =>
      b z.1 • z.2.1.1+√(1-(b z.1)^2) • z.2.1.2-(J z.1).adjoint z.2.2) :=
    (((hb.comp measurable_fst).smul measurable_snd.fst.fst).add
      ((Real.continuous_sqrt.measurable.comp (measurable_const.sub ((hb.comp measurable_fst).pow_const 2))).smul measurable_snd.fst.snd)).sub h1
  let proj2 := fun z : H×((X×X)×Y) => (z.1,b z.1 • z.2.1.1+√(1-(b z.1)^2) • z.2.1.2-(J z.1).adjoint z.2.2)
  have hproj2 : Measurable proj2 := measurable_fst.prodMk h2
  have hw : Measurable ((fun q : H×X => J q.1 q.2) ∘ proj2) := hJ.comp hproj2
  have hf : Measurable f := measurable_snd.snd.add hw
  refine ⟨retainingMap K f,retainingMap_markov K hf,?_⟩
  intro h
  rw [retainingMap_apply K hf,Kernel.prod_apply,Kernel.prod_apply,Kernel.const_apply,Kernel.const_apply]
  unfold sourceRetainedJoint Measure.fst
  rw [Measure.map_map measurable_fst (by unfold replaceProjection; fun_prop)]
  rfl

omit [FiniteDimensional ℝ Y] in
theorem actual_parametric_standardized (P : Kernel H X) [IsMarkovKernel P]
    (J : H→X→L[ℝ]Y) (hJT : Measurable (fun q : H×Y => (J q.1).adjoint q.2))
    (b : H→ℝ) (hb : Measurable b) (hb1 : ∀ h,(b h)^2<1) :
    ∃ K : Kernel (H×Y) X,IsMarkovKernel K ∧ ∀ q,K q=standardizedBayes (P q.1) (J q.1) (b q.1) q.2 := by
  let K : Kernel (H×Y) X := P.comap (Prod.fst : (H×Y)→H) measurable_fst
  let g := fun (q : (H×Y)) (u : X) => exp (exponent (b q.1) ((J q.1).adjoint q.2) u)
  have hg : Measurable (Function.uncurry g) := by
    unfold Function.uncurry g exponent
    have hh := hJT.comp (measurable_fst : Measurable (Prod.fst : (H×Y)×X→(H×Y)))
    fun_prop
  let z := fun q : (H×Y) => ∫ u,g q u ∂K q
  have hz : Measurable z := (hg.stronglyMeasurable.integral_kernel_prod_right' (κ:=K)).measurable
  let R := K.withDensity (fun q u => ENNReal.ofReal (g q u/z q))
  have hden : Measurable (Function.uncurry (fun q u => ENNReal.ofReal (g q u/z q))) :=
    (hg.div (hz.comp measurable_fst)).ennreal_ofReal
  have he (q : (H×Y)) : R q = posteriorReadKernel (P q.1) (J q.1) (b q.1) q.2 := by
    unfold R
    rw [Kernel.withDensity_apply K hden, posteriorReadKernel_apply,retainedPrior,Measure.tilted]
    simp only [K,Kernel.comap_apply,z,g]
  let : IsMarkovKernel R := ⟨fun q => by
    rw [he q]
    let : IsMarkovKernel (posteriorReadKernel (P q.1) (J q.1) (b q.1)) :=
      posteriorReadKernel_markov (P q.1) (J q.1) (hb1 q.1)
    infer_instance⟩
  let c := fun q : (H×Y) => (b q.1)^2
  let m := fun q : (H×Y) => b q.1 • (J q.1).adjoint q.2
  have hc : Measurable c := (hb.comp measurable_fst).pow_const 2
  have hm : Measurable m := (hb.comp measurable_fst).smul hJT
  refine ⟨sourceSparePrior R c m,sourceSparePrior_markov R hc hm,?_⟩
  intro q
  let : IsMarkovKernel (posteriorReadKernel (P q.1) (J q.1) (b q.1)) :=
    posteriorReadKernel_markov (P q.1) (J q.1) (hb1 q.1)
  rw [sourceSparePrior_apply R hc hm,standardizedBayes,sourceSparePrior_apply _ measurable_const (by fun_prop),he]

theorem physical_mark_parameter (K : Kernel H X) [IsMarkovKernel K]
    {c p : H→ℝ} (hc : Measurable c) (hp : Measurable p)
    (hc0 : ∀ h,0≤c h) (hc1 : ∀ h,c h≤1/128) (hp0 : ∀ h,10≤p h)
    {u : H→X} (hu : Measurable u) :
    Measurable (fun h => ∫⁻ y,ENNReal.ofReal (‖spareCovector (K h) (c h) (p h) y (u h)‖^2)
        ∂physicalMomentumLaw (K h) (c h) (p h)) := by
  let f := fun z : H×(X×X) => absoluteGain (c z.1) (p z.1) • z.2.1+
    √(physicalNoiseVariance (c z.1) (p z.1)) • z.2.2
  have hf : Measurable f := by unfold f physicalNoiseVariance absoluteGain spareVariance; fun_prop
  let L := retainingMap (K.prod (Kernel.const H γ)) f
  let : IsMarkovKernel L := retainingMap_markov _ hf
  have hL (h : H) : L h=physicalMomentumLaw (K h) (c h) (p h) := by
    unfold L
    rw [retainingMap_apply _ hf,Kernel.prod_apply,Kernel.const_apply,physical_law_is_absolute_observation]
  have h := ((spareCovector_measurable K hc hp hc0 hc1 hp0 hu).norm.pow_const 2).ennreal_ofReal
  simpa only [hL] using h.lintegral_kernel_prod_right' (κ:=L)

theorem actual_path_mark_parameter (P : Kernel H X) [IsMarkovKernel P]
    (J : H→X→L[ℝ]Y) (hJ : Measurable (fun q : H×X => J q.1 q.2))
    (hJT : Measurable (fun q : H×Y => (J q.1).adjoint q.2))
    (b : H→ℝ) (hb : Measurable b) (hb1 : ∀ h,(b h)^2≤1/128)
    {U : X→ℝ} {a : ℝ} {d : T→ℝ}
    (hW : ContDiff ℝ 2 (pathPotential U a d))
    (hPSD : ∀ x v,0≤fderiv ℝ (fderiv ℝ (pathPotential U a d)) x v v)
    (x : H→X) (A' : H→Y→T→X)
    (hRead : Measurable (fun z : H×Y => pathRead (x z.1) d (A' z.1) z.2)) (L : ℕ) :
    Measurable (fun h => (actualPathBracketPair (P h) (J h) (b h) hW (x h) (A' h) L).2) := by
  classical
  obtain ⟨ρ,hρ,hRE⟩ := actual_parametric_retained P J hJ hJT b hb
  obtain ⟨K,hK,hKE⟩ := actual_parametric_standardized P J hJT b hb (fun h => (hb1 h).trans_lt (by norm_num))
  let : IsMarkovKernel ρ := hρ
  let : IsMarkovKernel K := hK
  let : MeasurableSpace (X→L[ℝ]X) := borel _
  let : BorelSpace (X→L[ℝ]X) := ⟨rfl⟩
  let B := fun z : H×Y => pathFrame U a d hW (x z.1) (A' z.1) z.2
  have hB : Measurable B := (hessianRoot_continuous _ hW hPSD).measurable.comp hRead
  let hpH : (H×ℝ)×Y→H×Y := fun z => (z.1.1,z.2)
  have hh : Measurable hpH := measurable_fst.fst.prodMk measurable_snd
  let K' := K.comap hpH hh
  let ρ' : Kernel (H×ℝ) Y := ρ.comap (Prod.fst : H×ℝ→H) measurable_fst
  let q : (H×ℝ)×Y→ℝ := fun z => (b z.1.1)^2
  let τ : (H×ℝ)×Y→ℝ := fun z => max 10 z.1.2
  have hq : Measurable q := (hb.comp measurable_fst.fst).pow_const 2
  have hτ : Measurable τ := measurable_const.max measurable_fst.snd
  let G := fun (i : Fin (Module.finrank ℝ X)) (z : (H×ℝ)×Y) => ∫⁻ y,
    ENNReal.ofReal (‖spareCovector (K' z) (q z) (τ z) y (adjointFrame B i (hpH z))‖^2)
      ∂physicalMomentumLaw (K' z) (q z) (τ z)
  have hG (i) : Measurable (G i) := physical_mark_parameter K' hq hτ
    (fun z => sq_nonneg _) (fun z => hb1 z.1.1) (fun z => le_max_left _ _)
    ((adjoint_frame_measurable B hB i).comp hh)
  have hA := (Finset.measurable_sum Finset.univ (fun i _ => hG i)).lintegral_kernel_prod_right' (κ:=ρ')
  let : SFinite (bracketMeasure (L:ℝ)) := by unfold bracketMeasure; infer_instance
  have h := hA.lintegral_prod_right' (ν:=bracketMeasure L)
  change Measurable (fun t => ∫⁻ p,∫⁻ A,∑ i,directionalMarkPrice (standardizedBayes (P t) (J t) (b t))
    ((b t)^2) (adjointFrame (pathFrame U a d hW (x t) (A' t)) i) p A ∂(sourceRetainedJoint (P t) (J t) (b t)).fst ∂bracketMeasure L)
  simpa only [G,K',ρ',Kernel.comap_apply,hKE,hRE,hpH,q,τ,B,adjointFrame,directionalMarkPrice] using h

theorem K_j_length_measurable (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (J : ℝ→X→L[ℝ]Y)
    (hJ : Measurable (fun z : ℝ×X => J z.1 z.2))
    (hJT : Measurable (fun z : ℝ×Y => (J z.1).adjoint z.2))
    (b : ℝ→ℝ) (hb : Measurable b) (hb1 : ∀ s,(b s)^2≤1/128)
    {κ a : ℝ} (hk : 1≤κ) (ha : 0<a) {U : X→ℝ}
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x) (d : T→ℝ) (hd : (∑ i,(d i)^2)<1)
    (A' : ℝ→X→Y→T→X)
    (hRead : Measurable (fun q : (ℝ×X)×Y => pathRead q.1.2 d (A' q.1.1 q.1.2) q.2)) (L : ℕ) :
    let hW := (path_potential_regular hk ha hd hU hsc hLip x₀ hmode).1
    Measurable (fun s => (phasePrices Λ (J s) (b s) hW (A' s) L).2) := by
  intro hW
  let P : Kernel (ℝ×X) X := Λ.condKernel.comap Prod.snd measurable_snd
  let T1 : (ℝ×X)×X→ℝ×X := fun q => (q.1.1,q.2)
  let T2 : (ℝ×X)×Y→ℝ×Y := fun q => (q.1.1,q.2)
  have h1 : Measurable T1 := measurable_fst.fst.prodMk measurable_snd
  have h2 : Measurable T2 := measurable_fst.fst.prodMk measurable_snd
  let J' := fun q : ℝ×X => J q.1
  have hj : Measurable (fun q : (ℝ×X)×X => J' q.1 q.2) := by
    change Measurable ((fun z : ℝ×X => J z.1 z.2) ∘ T1)
    exact hJ.comp h1
  have hjt : Measurable (fun q : (ℝ×X)×Y => (J' q.1).adjoint q.2) := by
    change Measurable ((fun z : ℝ×Y => (J z.1).adjoint z.2) ∘ T2)
    exact hJT.comp h2
  have hPSD (z v : X) : 0≤fderiv ℝ (fderiv ℝ (pathPotential U a d)) z v v :=
    ((path_potential_regular hk ha hd hU hsc hLip x₀ hmode).2.1 z v).1
  have hMe := actual_path_mark_parameter P J' hj hjt (fun q => b q.1) (hb.comp measurable_fst)
    (fun q => hb1 q.1) hW hPSD (fun q => q.2) (fun q => A' q.1 q.2) hRead L
  simpa only [phasePrices,P,J',Kernel.comap_apply] using hMe.lintegral_prod_right' (ν:=Λ.fst)

end
end ColdStartV13.ClockActualPathLengthMeasurable
