import ColdStartV13.HeatCommutation
import ColdStartV13.HeatSpatialJets
import ColdStartV13.FisherSpatialCalculus

/-!
# The relative Fisher heat reaction for actual Gaussian densities

This closes the pointwise identity: analytic Gaussian jets supply the
time and spatial inputs of the abstract algebraic reaction.
-/

namespace ColdStartV13.FisherHeatPointwise

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open ColdStartV13.HeatEquation ColdStartV13.HeatSpatialJets ColdStartV13.HeatCommutation
open ColdStartV13.RelativeDeBruijn ColdStartV13.FisherSpatialCalculus
open ColdStartV13.FisherHeatTime ColdStartV13.FisherHeatReaction
open scoped Topology Laplacian ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι]

def logDensity (p : Measure E) (u : ℝ) (x : E) : ℝ := Real.log (density p u x)

theorem logDensity_contDiff (p : Measure E) [IsProbabilityMeasure p] {u : ℝ}
    (hu : 0 < u) (n : ℕ) :
    ContDiff ℝ (n:WithTop ℕ∞) (logDensity p u) :=
  (gaussian_density_contDiff_nat p hu n).log fun x =>
    ((gaussian_density_contDiff_pos p hu).2 x).ne'

theorem directional_density_eq (p : Measure E) [IsProbabilityMeasure p] {u : ℝ}
    (hu : 0 < u) (e : E) :
    directional (density p u) e =
      fun x => density p u x*directional (logDensity p u) e x := by
  funext x
  have hPos := (gaussian_density_contDiff_pos p hu).2 x
  have hd := (gaussian_density_contDiff_pos p hu).1.differentiable (by norm_num) x
  have h := (hd.hasFDerivAt.log hPos.ne').fderiv
  change fderiv ℝ (logDensity p u) x = _ at h
  unfold directional
  rw [h,smul_apply,smul_eq_mul]
  field_simp [hPos.ne']

theorem logHeatRate_eq_spatial (basis : OrthonormalBasis ι ℝ E)
    (p : Measure E) [IsProbabilityMeasure p] {u : ℝ} (hu : 0 < u) :
    logHeatRate p u =
      fun x => (Δ (logDensity p u) x+squaredScore basis (logDensity p u) x)/2 := by
  funext x
  have hPos := (gaussian_density_contDiff_pos p hu).2 x
  have hp := (gaussian_density_contDiff_pos p hu).1
  have hl := logDensity_contDiff p hu 2
  let l := logDensity p u
  let f := density p u
  have hD := hp.differentiable (by norm_num)
  have h (e : E) :
      directional (directional f e) e x =
        f x*(directional (directional l e) e x+directional l e x^2) := by
    change directional (directional (density p u) e) e x = _
    rw [directional_density_eq p hu e,
      directional_mul hD (directional_contDiff (n:=1) hl e).differentiable_one,
      directional_density_eq p hu e]
    unfold l f
    ring
  unfold logHeatRate squaredScore dot gradComponents
  rw [laplacian_as_sum basis hp,laplacian_as_sum basis hl]
  change (∑ i, directional (directional f (basis i)) (basis i) x)/(2*f x) =
    ((∑ i, directional (directional l (basis i)) (basis i) x)+
      ∑ i, directional l (basis i) x*directional l (basis i) x)/2
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  simp_rw [← pow_two]
  field_simp [show f x ≠ 0 from hPos.ne']

omit [MeasurableSpace E] [BorelSpace E] in
private theorem laplacian_differentiable (basis : OrthonormalBasis ι ℝ E) {f : E → ℝ}
    (hf : ContDiff ℝ 3 f) : Differentiable ℝ (Δ f) := by
  rw [laplacian_as_sum basis (hf.of_le (by norm_num))]
  exact Differentiable.fun_sum fun i _ =>
    (directional_contDiff (n:=1) (directional_contDiff (n:=2) hf _) _).differentiable_one

theorem scoreTangent_eq_spatial (basis : OrthonormalBasis ι ℝ E)
    (p : Measure E) [IsProbabilityMeasure p] {u : ℝ} (hu : 0 < u) (x : E) :
    (fun i => scoreTangent p u x (basis i)) =
      (1/2:ℝ) • gradComponents basis (Δ (logDensity p u)) x +
        act (hessComponents basis (logDensity p u) x) (gradComponents basis (logDensity p u) x) := by
  let l := logDensity p u
  have hL := logDensity_contDiff p hu 3
  have hD := laplacian_differentiable basis hL
  have hS := (squaredScore_contDiff (n:=1) basis (hL.of_le (by norm_num))).differentiable_one
  have h := grad_squaredScore basis (hL.of_le (by norm_num) : ContDiff ℝ 2 l) x
  funext i
  rw [← logHeatRate_directional p hu,logHeatRate_eq_spatial basis p hu]
  rw [show (fun x => (Δ l x+squaredScore basis l x)/2) =
      (fun x => (1/2:ℝ)*(Δ l x+squaredScore basis l x)) from funext fun x => by ring]
  have hAdd : Differentiable ℝ (fun y => Δ l y+squaredScore basis l y) := hD.add hS
  rw [directional_const_mul hAdd,
    directional_add (f:=Δ l) (g:=squaredScore basis l) hD hS]
  have hi := congrFun h i
  change directional (squaredScore basis l) (basis i) x =
    2*act (hessComponents basis l x) (gradComponents basis l x) i at hi
  change (1/2:ℝ)*(directional (Δ l) (basis i) x + directional (squaredScore basis l) (basis i) x) = _
  rw [hi]
  change (1/2:ℝ)*(directional (Δ l) (basis i) x+
    2*act (hessComponents basis l x) (gradComponents basis l x) i) =
      (1/2:ℝ)*directional (Δ l) (basis i) x+
        act (hessComponents basis l x) (gradComponents basis l x) i
  ring


def logRelative (p q : Measure E) (u : ℝ) (x : E) : ℝ := logDensity p u x-logDensity q u x

theorem logRelative_contDiff (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {u : ℝ} (hu : 0 < u) (n : ℕ) :
    ContDiff ℝ (n:WithTop ℕ∞) (logRelative p q u) :=
  (logDensity_contDiff p hu n).sub (logDensity_contDiff q hu n)

private theorem grad_logRelative (basis : OrthonormalBasis ι ℝ E)
    (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {u : ℝ} (hu : 0 < u) (x : E) :
    gradComponents basis (logRelative p q u) x =
      gradComponents basis (logDensity p u) x-gradComponents basis (logDensity q u) x := by
  funext i
  change directional (fun x => logDensity p u x-logDensity q u x) (basis i) x = _
  rw [directional_sub (logDensity_contDiff p hu 1).differentiable_one
    (logDensity_contDiff q hu 1).differentiable_one]
  rfl

private theorem hess_logRelative (basis : OrthonormalBasis ι ℝ E)
    (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {u : ℝ} (hu : 0 < u) (x : E) :
    hessComponents basis (logRelative p q u) x =
      hessComponents basis (logDensity p u) x-hessComponents basis (logDensity q u) x := by
  have hp := logDensity_contDiff p hu 2
  have hq := logDensity_contDiff q hu 2
  funext i j
  change directional (directional (fun x => logDensity p u x-logDensity q u x) (basis i)) (basis j) x = _
  rw [directional_sub (hp.differentiable (by norm_num)) (hq.differentiable (by norm_num)),
    directional_sub (directional_contDiff (n:=1) hp _).differentiable_one
      (directional_contDiff (n:=1) hq _).differentiable_one]
  rfl

private theorem grad_laplacian_logRelative (basis : OrthonormalBasis ι ℝ E)
    (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {u : ℝ} (hu : 0 < u) (x : E) :
    gradComponents basis (Δ (logRelative p q u)) x =
      gradComponents basis (Δ (logDensity p u)) x-gradComponents basis (Δ (logDensity q u)) x := by
  have hp := logDensity_contDiff p hu 3
  have hq := logDensity_contDiff q hu 3
  have h : Δ (logRelative p q u) = fun y => Δ (logDensity p u) y-Δ (logDensity q u) y :=
    funext fun y => (hp.of_le (by norm_num)).contDiffAt.laplacian_sub (hq.of_le (by norm_num)).contDiffAt
  rw [h]
  funext i
  unfold gradComponents
  rw [directional_sub (laplacian_differentiable basis hp) (laplacian_differentiable basis hq)]
  rfl

theorem relativeScoreTangent_eq_spatial (basis : OrthonormalBasis ι ℝ E)
    (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {u : ℝ} (hu : 0 < u) (x : E) :
    (fun i => scoreTangent p u x (basis i)-scoreTangent q u x (basis i)) =
      (1/2:ℝ) • gradComponents basis (Δ (logRelative p q u)) x +
        act (hessComponents basis (logDensity q u) x) (gradComponents basis (logRelative p q u) x) +
        act (hessComponents basis (logRelative p q u) x)
          (gradComponents basis (logDensity q u) x+gradComponents basis (logRelative p q u) x) := by
  change (fun i => scoreTangent p u x (basis i))-(fun i => scoreTangent q u x (basis i)) = _
  rw [scoreTangent_eq_spatial basis p hu,scoreTangent_eq_spatial basis q hu,
    grad_laplacian_logRelative basis p q hu,grad_logRelative basis p q hu,hess_logRelative basis p q hu]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,act,sub_mul,mul_sub,mul_add,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

theorem directionalFisherTangent_sum_eq (basis : OrthonormalBasis ι ℝ E)
    (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {u : ℝ} (hu : 0 < u) (x : E) :
    ∑ i, directionalFisherTangent p q u x (basis i) =
      (Δ (fun y => density p u y*squaredScore basis (logRelative p q u) y)) x/2 -
        density p u x*hsEnergy (hessComponents basis (logRelative p q u) x) +
        2*density p u x*dot (gradComponents basis (logRelative p q u) x)
          (act (hessComponents basis (logDensity q u) x) (gradComponents basis (logRelative p q u) x)) := by
  let lp := logDensity p u
  let lq := logDensity q u
  let l := logRelative p q u
  let f := density p u
  let F := fun y => f y*squaredScore basis l y
  have hL := logRelative_contDiff p q hu 3
  have hF := (gaussian_density_contDiff_pos p hu).1
  have hS := squaredScore_contDiff (n:=2) basis hL
  let a := gradComponents basis l x
  let b := gradComponents basis lq x
  let d := gradComponents basis (Δ l) x
  let da := fun i => scoreTangent p u x (basis i)-scoreTangent q u x (basis i)
  let gp := gradComponents basis f x
  let gs := gradComponents basis (squaredScore basis l) x
  let A := hessComponents basis l x
  let B := hessComponents basis lq x
  let ds := (Δ (squaredScore basis l)) x
  have hA (i j : ι) : A i j = A j i := by
    unfold A hessComponents
    rw [directional_directional_symm (hL.of_le (by norm_num)) (basis i) (basis j)]
  have hda : da = (1/2:ℝ) • d + act B a + act A (b+a) := relativeScoreTangent_eq_spatial basis p q hu x
  have hgp : gp = f x • (b+a) := by
    funext i
    have h := congrFun (grad_logRelative basis p q hu x) i
    change a i = gradComponents basis lp x i-b i at h
    change directional (density p u) (basis i) x = _
    rw [directional_density_eq p hu]
    change _ = f x*(b i+a i)
    rw [h]
    unfold gradComponents lp f
    ring
  have hgs : gs = (2:ℝ) • act A a := grad_squaredScore basis (hL.of_le (by norm_num)) x
  have hds : ds = 2*hsEnergy A+2*dot a d := laplacian_squaredScore basis hL x
  have hΔF : Δ F x = f x*ds+2*dot gp gs+dot a a*Δ f x := by
    rw [laplacian_product basis hF hS]
    change f x*ds+dot a a*Δ f x+2*dot gp gs = _
    ring
  have h := reaction_identity (f x) (Δ f x) a b d da gp gs A B ds hA hda hgp hgs hds
  have he (i : ι) : scoreDifference p q u x (basis i) = a i := by
    have hh := congrFun (grad_logRelative basis p q hu x) i
    exact hh.symm
  change _ = Δ F x/2-f x*hsEnergy A+2*f x*dot a (act B a)
  rw [hΔF,← h]
  simp only [directionalFisherTangent,he,dot,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change Δ f x/2*a i^2 = Δ f x/2*(a i*a i)
    ring
  · apply Finset.sum_congr rfl
    intro i _
    change 2*f x*a i*da i = 2*f x*(a i*da i)
    ring

end
end ColdStartV13.FisherHeatPointwise
