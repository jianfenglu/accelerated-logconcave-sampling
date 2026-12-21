import ColdStartV13.VisitInitialPositionCotangent
import ColdStartV13.VisitAggregateAdjoint
import ColdStartV13.VisitJetPolyPrice

namespace ColdStartV13.VisitInitialTestedCotangent
open MeasureTheory ProbabilityTheory Set ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitChartDivergence ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitInitialPositionCotangent
open ColdStartV13.VisitAggregateAdjoint ColdStartV13.VisitNativePairAdjoints
open ColdStartV13.VisitNativeDensityIBP ColdStartV13.VisitWeakAggregateIBP
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitTranslatedPolyIntegral
open ColdStartV13.ExponentialSquareMoment ColdStartV13.VisitJetPolyPrice
open scoped ContDiff BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 800000

section Testing
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I]

def delta (p : E→ℝ) (W : E→E) (x : E) : ℝ :=
  -fderiv ℝ (Real.log ∘ p) x (W x)-div W x

/-- The first-order full-vector raw Haar adjoint. In contrast with the
gain pair-column donor there is no differentiated divergence. All
quantitative caps here are qualitative polynomial growth for cutoff,
not the manuscript's small-Neumann remainder estimate. -/
theorem tested_vector (m : Measure E) [m.IsAddHaarMeasure] (p φ : E→ℝ)
    (W : E→E) (b : Module.Basis I ℝ E)
    (hp : ContDiff ℝ 1 p) (hpos : ∀x,0<p x)
    (hφ : ContDiff ℝ 1 φ) (hW : ContDiff ℝ 1 W)
    [IsFiniteMeasure (densityLaw m p)] (hm : HasMoment (densityLaw m p))
    (hP : ∀ i,Poly (dir (Real.log ∘ p) (b i))) (hT : Poly φ)
    (hDT : ∀ i,Poly (dir φ (b i)))
    (hW0 : ∀ i,Poly (coord b W i))
    (hW1 : ∀ i,Poly (dir (coord b W i) (b i))) :
    Integrable (fun x=>φ x*delta p W x) (densityLaw m p) ∧
    Integrable (fun x=>fderiv ℝ φ x (W x)) (densityLaw m p) ∧
    (∫ x,φ x*delta p W x ∂densityLaw m p) =
      ∫ x,fderiv ℝ φ x (W x) ∂densityLaw m p := by
  classical
  let μ := densityLaw m p
  let N := coord b W
  let S := fun i=>dir (Real.log ∘ p) (b i)
  let L := fun i x=>φ x*(-S i x*N i x-dir (N i) (b i) x)
  let R := fun i x=>dir φ (b i) x*N i x
  have hcoord (i : I) : ContDiff ℝ 1 (N i) := (b.coord i).toContinuousLinearMap.contDiff.comp hW
  have hscalar (i : I) : Integrable (L i) μ ∧ Integrable (R i) μ ∧
      (∫x,L i x ∂μ)=∫x,R i x ∂μ := by
    let e := b i
    have hS := dir_cont (hp.log (fun x=>(hpos x).ne')) e
    have hφD := dir_cont hφ e
    have hND := dir_cont (hcoord i) e
    have a := poly_int hm ((hP i).mul (hT.mul (hW0 i)))
      (hS.mul (hφ.continuous.mul (hcoord i).continuous))
    have b₁ := poly_int hm (hT.mul (hW0 i)) (hφ.continuous.mul (hcoord i).continuous)
    have c := poly_int hm ((hDT i).mul (hW0 i)) (hφD.mul (hcoord i).continuous)
    have d := poly_int hm (hT.mul (hW1 i)) (hφ.continuous.mul hND)
    have hi := density_coordinate_ibp m p φ (N i) e hpos hp.differentiable_one
      hφ.differentiable_one (hcoord i).differentiable_one a b₁ c d
    refine ⟨(a.neg.sub d).congr (ae_of_all _ (fun x=>?_)),c,hi⟩
    change -(S i x*(φ x*N i x))-φ x*dir (N i) (b i) x = L i x
    dsimp only [L]
    ring
  have hexp (g : E→ℝ) (x : E) :
      fderiv ℝ g x (W x)=∑ i,dir g (b i) x*N i x := by
    have h := congrArg (fderiv ℝ g x) (b.sum_repr (W x))
    rw [map_sum] at h
    rw [←h]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl
  have hL (x : E) : φ x*delta p W x=∑ i,L i x := by
    unfold delta
    rw [hexp,trace_coord b W hW,sub_eq_add_neg,←neg_add,←Finset.sum_add_distrib,
      ←Finset.sum_neg_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hR (x : E) : fderiv ℝ φ x (W x)=∑ i,R i x := hexp _ _
  have ha := integrable_finsetSum Finset.univ (fun i _=>(hscalar i).1)
  have hb := integrable_finsetSum Finset.univ (fun i _=>(hscalar i).2.1)
  refine ⟨ha.congr (ae_of_all _ (fun x=>(hL x).symm)),
    hb.congr (ae_of_all _ (fun x=>(hR x).symm)),?_⟩
  simp_rw [hL,hR]
  rw [integral_finsetSum _ (fun i _=>(hscalar i).1),
    integral_finsetSum _ (fun i _=>(hscalar i).2.1)]
  exact Finset.sum_congr rfl (fun i _=>(hscalar i).2.2)
end Testing


section ActualReference
variable {d n : ℕ} {I : Type*} [Fintype I]
local notation "X" => Space d
local notation "S" => State d n

/-- Coordinates of the true initial difference paired with the
undisturbed raw mark. The right side still uses the genuine raw derivative
of that mark. This is the exact first-order integration, before any
Gaussian regression rate or small a enters. -/
theorem tested_position_vector (P : Measure X) [IsProbabilityMeasure P]
    (R : X→L[ℝ]ArraySpace n d) (t : ℝ) (ht : 0<1-t^2)
    (C : S≃S) (hC : ContDiff ℝ 2 C) (hi : ContDiff ℝ 2 C.symm)
    (f : S→ℝ) (hf : ContDiff ℝ 1 f) (hpos : ∀ y,0<f y)
    (u : S→X) (e : Fin d→X) (b : Module.Basis I ℝ S)
    [IsFiniteMeasure (densityLaw (vol d n) f)] (hm : HasMoment (densityLaw (vol d n) f))
    (hfJ : Jet (fderiv ℝ (Real.log ∘ f))) (hu : Jet u)
    (hW : ∀ i,Jet (correction C (e i,0))) :
    let μ := densityLaw (vol d n) f
    let D := fun i y =>
      posScore (obs C f) (rdens P R t) (C y) (e i) -
        posScore f (rdens P R 0) y (e i) -
        (forceRead P R t (C y) (e i)-forceRead P R 0 y (e i))
    let W := fun i=>correction C (e i,0)
    (∫ y,∑ i,⟪e i,u y⟫_ℝ*D i y ∂μ) =
      ∫ y,∑ i,⟪e i,fderiv ℝ u y (W i y)⟫_ℝ ∂μ := by
  intro μ D W
  let : (vol d n).IsAddHaarMeasure := by unfold vol; infer_instance
  let E := fun i : Fin d=>innerSL ℝ (e i)
  let φ := fun i : Fin d=>E i ∘ u
  have hg {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (M : G→L[ℝ]ℝ) {h : S→G} (hj : Jet h) : Poly (M ∘ h) := by
    obtain ⟨K,hK,r,hv⟩ := (hj.linear_after M).val
    exact ⟨K,hK,r,fun x=>by simpa using hv x⟩
  have hpDir (j : I) : Poly (dir (Real.log ∘ f) (b j)) := by
    let T : (S→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ (b j)
    change Poly (T ∘ fderiv ℝ (Real.log ∘ f))
    exact hg T hfJ
  have hh (i : Fin d) := tested_vector (vol d n) f (φ i) (W i) b hf hpos
    ((hu.linear_after (E i)).smooth) (hW i).smooth hm hpDir (hg (E i) hu)
    (fun j=>(hu.linear_after (E i)).dir_poly (b j))
    (fun j=>hg (b.coord j).toContinuousLinearMap (hW i))
    (fun j=>((hW i).linear_after (b.coord j).toContinuousLinearMap).dir_poly (b j))
  have he (i : Fin d) (y : S) : D i y=delta f (W i) y :=
    cotangent P R t ht C hC hi f hf.differentiable_one hpos y (e i)
  have hR (i : Fin d) (y : S) :
      fderiv ℝ (φ i) y (W i y) = ⟪e i,fderiv ℝ u y (W i y)⟫_ℝ := by
    rw [show fderiv ℝ (φ i) y=(E i).comp (fderiv ℝ u y) from
      ((E i).hasFDerivAt.comp y (hu.smooth.differentiable_one y).hasFDerivAt).fderiv]
    rfl
  simp_rw [he,←hR]
  change (∫ y,∑ i,φ i y*delta f (W i) y ∂μ) =
    ∫ y,∑ i,fderiv ℝ (φ i) y (W i y) ∂μ
  rw [integral_finsetSum _ (fun i _=>(hh i).1),integral_finsetSum _ (fun i _=>(hh i).2.1)]
  exact Finset.sum_congr rfl (fun i _=>(hh i).2.2)
end ActualReference

#print axioms tested_vector
#print axioms tested_position_vector
end
end ColdStartV13.VisitInitialTestedCotangent
