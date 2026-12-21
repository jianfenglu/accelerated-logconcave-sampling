import ColdStartV13.FisherHeatReaction
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Finite-dimensional spatial identities for relative Fisher dissipation

Here the identities use genuine Fréchet derivatives and Mathlib's
Laplacian; no derivative arrays are postulated.
-/

namespace ColdStartV13.FisherSpatialCalculus

open MeasureTheory InnerProductSpace
open ColdStartV13.RelativeDeBruijn ColdStartV13.FisherHeatReaction
open scoped Laplacian

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] in
theorem directional_contDiff {n : ℕ} {f : E → ℝ}
    (hf : ContDiff ℝ ((n:WithTop ℕ∞)+1) f) (e : E) :
    ContDiff ℝ (n:WithTop ℕ∞) (directional f e) :=
  (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp (hf.fderiv_right (by rfl))

omit [FiniteDimensional ℝ E] in
theorem directional_add {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (e : E) : directional (fun x => f x+g x) e = fun x => directional f e x+directional g e x := by
  funext x
  simp only [directional, fderiv_fun_add (hf x) (hg x), add_apply]

omit [FiniteDimensional ℝ E] in
theorem directional_sub {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (e : E) : directional (fun x => f x-g x) e = fun x => directional f e x-directional g e x := by
  funext x
  simp only [directional, fderiv_fun_sub (hf x) (hg x), sub_apply]

omit [FiniteDimensional ℝ E] in
theorem directional_mul {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (e : E) :
    directional (fun x => f x*g x) e = fun x => f x*directional g e x+g x*directional f e x := by
  funext x
  have h := ((hf x).hasFDerivAt.mul ((hg x).hasFDerivAt)).fderiv
  unfold directional
  change fderiv ℝ (f*g) x e = _
  rw [h]
  simp only [add_apply,smul_apply,smul_eq_mul]

omit [FiniteDimensional ℝ E] in
theorem directional_sq {f : E → ℝ} (hf : Differentiable ℝ f) (e : E) :
    directional (fun x => f x^2) e = fun x => 2*f x*directional f e x := by
  simp_rw [pow_two,directional_mul hf hf]
  funext x
  ring

omit [FiniteDimensional ℝ E] in
theorem directional_const_mul {f : E → ℝ} (hf : Differentiable ℝ f) (c : ℝ) (e : E) :
    directional (fun x => c*f x) e = fun x => c*directional f e x := by
  funext x
  unfold directional
  rw [((hf x).hasFDerivAt.const_mul c).fderiv,smul_apply,smul_eq_mul]

omit [FiniteDimensional ℝ E] in
theorem directional_sum {f : ι → E → ℝ} (hf : ∀ i, Differentiable ℝ (f i)) (e : E) :
    directional (fun x => ∑ i, f i x) e = fun x => ∑ i, directional (f i) e x := by
  funext x
  unfold directional
  rw [fderiv_fun_sum (fun i _ => hf i x),sum_apply]

omit [FiniteDimensional ℝ E] in
theorem directional_directional_symm {f : E → ℝ} (hf : ContDiff ℝ 2 f) (e g : E) :
    directional (directional f e) g = directional (directional f g) e := by
  funext x
  have hl := (hf.fderiv_right (m:=1) (by norm_num)).differentiable_one x
  have h₁ : directional (directional f e) g x = fderiv ℝ (fderiv ℝ f) x g e := by
    unfold directional
    exact congrFun (congrArg DFunLike.coe
      (((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x hl.hasFDerivAt).fderiv)) g
  have h₂ : directional (directional f g) e x = fderiv ℝ (fderiv ℝ f) x e g := by
    unfold directional
    exact congrFun (congrArg DFunLike.coe
      (((ContinuousLinearMap.apply ℝ ℝ g).hasFDerivAt.comp x hl.hasFDerivAt).fderiv)) e
  rw [h₁,h₂]
  exact second_derivative_symmetric (fun z => (hf.differentiable (by norm_num) z).hasFDerivAt)
    hl.hasFDerivAt g e

open Lean Elab Term Meta in
local elab "heat_laplacian_sum%" : term => do
  let mod := `ColdStartV13.RelativeDeBruijn
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `laplacian_sum))

theorem laplacian_as_sum (basis : OrthonormalBasis ι ℝ E) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) :
    Δ f = fun x => ∑ i, directional (directional f (basis i)) (basis i) x :=
  funext fun x => (heat_laplacian_sum%) basis hf x

theorem laplacian_directional (basis : OrthonormalBasis ι ℝ E) {f : E → ℝ}
    (hf : ContDiff ℝ 3 f) (e : E) : Δ (directional f e) = directional (Δ f) e := by
  have h₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have h₃ (v : E) : ContDiff ℝ 2 (directional f v) := directional_contDiff (n:=2) hf v
  rw [laplacian_as_sum basis (h₃ e),laplacian_as_sum basis h₂,
    directional_sum (fun i => (directional_contDiff (n:=1) (h₃ (basis i)) (basis i)).differentiable_one)]
  funext x
  apply Finset.sum_congr rfl
  intro i _
  rw [directional_directional_symm h₂ e (basis i)]
  rw [directional_directional_symm (h₃ (basis i)) e (basis i)]

theorem laplacian_product (basis : OrthonormalBasis ι ℝ E) {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    (Δ (fun x => f x*g x)) x =
      f x*(Δ g) x + g x*(Δ f) x +
        2*dot (fun i => directional f (basis i) x) (fun i => directional g (basis i) x) := by
  have hdf := hf.differentiable (by norm_num)
  have hdg := hg.differentiable (by norm_num)
  have hD (v : E) :
      Differentiable ℝ (directional f v) ∧ Differentiable ℝ (directional g v) :=
    ⟨(directional_contDiff (n:=1) hf v).differentiable_one,
      (directional_contDiff (n:=1) hg v).differentiable_one⟩
  rw [laplacian_as_sum basis (hf.mul hg),laplacian_as_sum basis hf,laplacian_as_sum basis hg]
  change (∑ i, directional (directional (fun y => f y*g y) (basis i)) (basis i) x) = _
  simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hfg : Differentiable ℝ (fun y => f y*directional g (basis i) y) :=
    hdf.mul (hD (basis i)).2
  have hgf : Differentiable ℝ (fun y => g y*directional f (basis i) y) :=
    hdg.mul (hD (basis i)).1
  rw [directional_mul hdf hdg (basis i), directional_add hfg hgf,
    directional_mul hdf (hD (basis i)).2, directional_mul hdg (hD (basis i)).1]
  ring

def gradComponents (basis : OrthonormalBasis ι ℝ E) (f : E → ℝ) (x : E) : ι → ℝ :=
  fun i => directional f (basis i) x

def hessComponents (basis : OrthonormalBasis ι ℝ E) (f : E → ℝ) (x : E) : ι → ι → ℝ :=
  fun i j => directional (directional f (basis i)) (basis j) x

def squaredScore (basis : OrthonormalBasis ι ℝ E) (f : E → ℝ) (x : E) : ℝ :=
  dot (gradComponents basis f x) (gradComponents basis f x)

omit [FiniteDimensional ℝ E] in
theorem squaredScore_contDiff (basis : OrthonormalBasis ι ℝ E) {n : ℕ} {f : E → ℝ}
    (hf : ContDiff ℝ ((n:WithTop ℕ∞)+1) f) :
    ContDiff ℝ (n:WithTop ℕ∞) (squaredScore basis f) := by
  unfold squaredScore dot gradComponents
  exact ContDiff.sum fun i _ => (directional_contDiff hf (basis i)).mul (directional_contDiff hf (basis i))

omit [FiniteDimensional ℝ E] in
theorem grad_squaredScore (basis : OrthonormalBasis ι ℝ E) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (x : E) :
    gradComponents basis (squaredScore basis f) x =
      (2:ℝ) • act (hessComponents basis f x) (gradComponents basis f x) := by
  funext i
  change directional (fun y => ∑ j, directional f (basis j) y*directional f (basis j) y)
    (basis i) x = _
  have hD (j : ι) := (directional_contDiff (n:=1) hf (basis j)).differentiable_one
  have hDD (j : ι) : Differentiable ℝ (fun y => directional f (basis j) y*directional f (basis j) y) :=
    (hD j).mul (hD j)
  rw [directional_sum hDD]
  simp only [act,hessComponents,gradComponents,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [directional_mul (hD j) (hD j),directional_directional_symm hf (basis j) (basis i)]
  ring

theorem laplacian_squaredScore (basis : OrthonormalBasis ι ℝ E) {f : E → ℝ}
    (hf : ContDiff ℝ 3 f) (x : E) :
    (Δ (squaredScore basis f)) x =
      2*hsEnergy (hessComponents basis f x) +
      2*dot (gradComponents basis f x) (gradComponents basis (Δ f) x) := by
  let g := fun i => directional f (basis i)
  have hg (i : ι) : ContDiff ℝ 2 (g i) := directional_contDiff (n:=2) hf _
  have hsum : Δ (squaredScore basis f) = fun y => ∑ i, Δ (fun z => g i z*g i z) y := by
    unfold squaredScore dot gradComponents
    change Δ (fun y => ∑ i, g i y*g i y) = _
    rw [laplacian_as_sum basis (ContDiff.sum fun i _ => (hg i).mul (hg i))]
    funext y
    have h₁ (i : ι) := directional_sum (fun j => ((hg j).mul (hg j)).differentiable
      (by norm_num)) (basis i)
    simp_rw [h₁]
    have h₂ (i : ι) := directional_sum (fun j =>
      (directional_contDiff (n:=1) ((hg j).mul (hg j)) (basis i)).differentiable_one) (basis i)
    simp_rw [h₂,laplacian_as_sum basis ((hg _).mul (hg _))]
    exact Finset.sum_comm
  rw [hsum]
  simp_rw [laplacian_product basis (hg _) (hg _) x]
  simp only [hsEnergy,hessComponents,gradComponents,dot]
  simp_rw [show ∀ i, Δ (g i) = directional (Δ f) (basis i) from
    fun i => laplacian_directional basis hf (basis i)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hh : (∑ j, 2*(directional (g i) (basis j) x * directional (g i) (basis j) x)) =
    ∑ j, 2*directional (g i) (basis j) x^2 := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hh]
  unfold g
  ring

end
end ColdStartV13.FisherSpatialCalculus
