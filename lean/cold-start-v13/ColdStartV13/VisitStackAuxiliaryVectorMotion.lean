import ColdStartV13.VisitStackAuxiliaryBareGeometry
import ColdStartV13.VisitStackAuxiliaryBareDirection
import ColdStartV13.VisitCoefficientLocalZeroResidual

namespace ColdStartV13.VisitStackAuxiliaryVectorMotion
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientLocalZeroFibre
open ColdStartV13.VisitCoefficientLocalZeroResidual ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientNativeChartData
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.ClockTableHessian
open ColdStartV13.VisitCoefficientLocalBareDirection ColdStartV13.VisitStackAuxiliaryPreadjoint
open ColdStartV13.VisitStackAuxiliaryBareDirection ColdStartV13.VisitStackAuxiliaryBareGeometry
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree
open ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.GaussianObservationTwo
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- The actual uncompressed bare vector differentiates only in the current
G block along coefficient motion. The true earlier nonlinear centers
and all other tags are fixed, not averaged away. -/
theorem actual (C : Data d) (x : X) {r g₁ g₂ : ℝ} (hr : 0<r) (hr1 : r≤1) (hg : g₁^2+g₂^2<1)
    (i : Clock C.p) (l : List (Clock C.p)) (j : Fin (size C.p C.H))
    (hj : ((physicalWeights C.p C.H).get j).1=ColdStartV13.ComparisonTableTree.Frame.nodePath i l)
    (ζ : Reduction C.p C.H) {s τ β p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hτ : τ∈Icc (0:ℝ) 1)
    (μ : Measure X) (hp : 1≤p) (hβ : β^2=p/(1+p))
    (u : Times) (θ : X→B≃ᵐB) (hθ : ∀x z,θ x z=z+correction C.frame hr hr1 u x z)
    (y : ArraySpace (Total C.p C.H+1) d) :
    let e := full β (localRetained ζ j s τ)
    let h := tangent β (localRetained ζ j s τ) (localDirection ζ j s)
    let w := z μ β (normalizedRead β e y)
    let η := s*reduced C.p C.H ζ j
    let α := VisitCoefficientFreshPhysicalCenter.center C.frame x i l y
    let b := (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
    let U₀ := scaledPotential C.U C.a
    let μ₀ := gibbs U₀
    let Q := meanForce μ₀ U₀ (r*noiseScale g₁ g₂)
    let Q₀ := meanForce μ₀ U₀ r α
    fderiv ℝ (Vsrc C x r g₁ g₂ i l j θ) y (velocity μ β e h y)=
      η • fderiv ℝ (preadjoint r g₁ g₂ (θ α) Q α Q₀) b (0,w) := by
  intro e h w η α b U₀ μ₀ Q Q₀
  let T := chart C.frame r x i l j
  let a₀ : ArraySpace (Total C.p C.H+1) d→X :=
    fun v=>VisitCoefficientFreshPhysicalCenter.center C.frame x i l v
  let Z₀ : ArraySpace (Total C.p C.H+1) d→B :=
    fun v=>(readBlock (noise j).castSucc v,readBlock (active j).castSucc v)
  let R₀ := meanForce μ₀ U₀ r
  let G := fun a=>preadjoint r g₁ g₂ (θ a) Q a (R₀ a)
  have hRead (v : ArraySpace (Total C.p C.H+1) d) :
      (marksCLM d (T v)).ofLp=Z₀ v := by
    have hP : localP (d:=d) j v=slots (Z₀ v).1 (Z₀ v).2 := by
      simp only [localP,add_apply,ContinuousLinearMap.comp_apply,Z₀,slots]
    have hT : T v=Y0 r (a₀ v) (Z₀ v).1 (Z₀ v).2 := by
      change includeBlock none (r⁻¹ • a₀ v)+localP (d:=d) j v=_
      exact congrArg (fun q=>includeBlock none (r⁻¹ • a₀ v)+q) hP
    rw [hT,refresh_marks]
  have hV : (fun v=>G (a₀ v) (marksCLM d (T v)).ofLp)=(Vsrc C x r g₁ g₂ i l j θ) := by
    funext v
    rw [hRead]; rfl
  have hv : DifferentiableAt ℝ (Vsrc C x r g₁ g₂ i l j θ) y :=
    (vector C x hr hr1 hg i l j u θ hθ).differentiable (by norm_num) y
  have hGa : DifferentiableAt ℝ (G α) b := by
    have hA : 90≤C.A := by have := C.hA;omega
    obtain ⟨θ',hθ',_,hΘ,_⟩ := VisitFreshActualPairChart.actual_pair_chart hA C.k16 rfl C.cut C.hk
      hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode u
    have he : θ'=θ := by
      funext v
      apply MeasurableEquiv.ext
      funext a
      exact (hθ' v a).trans (hθ v a).symm
    subst θ'
    have hIn : ContDiff ℝ ω (fun z : B=>(α,z)) := contDiff_const.prodMk contDiff_id
    have hθ₀ : Differentiable ℝ (θ α) :=
      (hΘ.comp hIn).differentiable (by simp)
    have hs₀ : 0<noiseScale g₁ g₂ := by
      rw [noiseScale,gainNorm,Real.sq_sqrt (by positivity)]
      exact Real.sqrt_pos.mpr (sub_pos.mpr hg)
    have hQ : Differentiable ℝ Q :=
      (ClockTableHessian.actual_physical_force_smooth C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode
        (r*noiseScale g₁ g₂) (mul_pos hr hs₀) 1).differentiable (by norm_num)
    let m : B→X := fun w=>α+r • gainRead g₁ g₂ (θ α w)
    have hConst : Differentiable ℝ (fun _ : B=>α) := differentiable_const α
    have hm : Differentiable ℝ m := hConst.add
      (((gainRead g₁ g₂).differentiable.comp hθ₀).const_smul r)
    let q : B→X := Q ∘ m
    have hq : Differentiable ℝ q := hQ.comp hm
    let L : X→L[ℝ]B := along g₁ g₂
    have hAlong : Differentiable ℝ (fun w : B=>L (q w)) := by
      change Differentiable ℝ ((L : X→B) ∘ q)
      exact L.differentiable.comp hq
    exact ((hq.sub_const (R₀ α)).prodMk (((hθ₀.sub differentiable_id).const_smul r⁻¹).add hAlong)) b
  have hb : DifferentiableAt ℝ (fun v=>G (a₀ v) (marksCLM d (T v)).ofLp) y := hV.symm ▸ hv
  have hGa' : DifferentiableAt ℝ (G α) (marksCLM d (T y)).ofLp := (hRead y).symm ▸ hGa
  have H := VisitStackAuxiliaryBareDirection.actual C x r g₁ g₂ i l j hj ζ hs hτ μ hp hβ y
    (fun x z=>θ x z) Q R₀ hb hGa'
  change fderiv ℝ (fun v=>G (a₀ v) (marksCLM d (T v)).ofLp) y (velocity μ β e h y)=
    fderiv ℝ (G α) (marksCLM d (T y)).ofLp (along 0 η w) at H
  rw [hV,hRead y] at H
  rw [H]
  rw [show along 0 η w=η • ((0:X),w) from
      Prod.ext (by simp [along]) (by rfl),map_smul]
end
end ColdStartV13.VisitStackAuxiliaryVectorMotion
#print axioms ColdStartV13.VisitStackAuxiliaryVectorMotion.actual
