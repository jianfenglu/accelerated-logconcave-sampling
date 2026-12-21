import ColdStartV13.V0903TimeLocalTail
import Mathlib.Analysis.Calculus.ContDiff.Deriv
namespace ColdStartV13.V0903TimeReadTail
open Real MeasureTheory ContinuousLinearMap Filter
open scoped Topology
noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A positive likelihood read on a C¹ family of bounded linear observations,
including the fixed chart's Jacobian and a Lipschitz inverse. A Gaussian
envelope at the one evaluation point produces a common integrable envelope
for the old mass and its time derivative in a genuine neighborhood. -/
theorem local_read (k : Y→ℝ) (hk : Differentiable ℝ k) (hp : ∀x,0<k x)
    {K : ℝ} (hK : 0≤K) (hgrad : ∀x,‖fderiv ℝ (log ∘ k) x‖≤K*(1+‖x‖))
    (A : X→ℝ) (hA : ∀z,0<A z) (invC : X→X) {J : NNReal} (hC : LipschitzWith J invC)
    (L : ℝ→X→L[ℝ]Y) {s : ℝ} (hL : ContDiffAt ℝ 1 L s) {B b D g : ℝ} (hB : 0<B) (hb : 0<b) (hD : 0<D) (hg : 0<g) :
    let f := fun t z=>A z*k (L t (invC z))
    (∀z,f s z≤B*exp (-b*‖z‖^2)) → (∀z,D*exp (-g*‖z‖^2)≤f s z) →
    ∃ B'>0, ∃ W≥0,∃ D'>0,∃ g'>0,∀ᶠ t in 𝓝 s, ∀z,
      D'*exp (-g'*‖z‖^2)≤f t z ∧
      f t z≤B'*exp (-(b/2)*‖z‖^2) ∧
      |deriv (fun u=>f u z) t|≤W*(1+‖z‖)^2*(B'*exp (-(b/2)*‖z‖^2)) := by
  intro f hbase hlow
  let N := 1+‖L s‖+‖deriv L s‖
  let M := 1+(J:ℝ)+‖invC 0‖
  have hN : 0≤N := by dsimp [N]; positivity
  have hM : 0≤M := by dsimp [M]; positivity
  have size (z:X) : ‖invC z‖≤M*(1+‖z‖) := by
    have h := hC.norm_sub_le z 0
    rw [sub_zero] at h
    have hh := norm_le_norm_sub_add (invC z) (invC 0)
    dsimp only [M]
    nlinarith [J.coe_nonneg,norm_nonneg (invC 0),norm_nonneg z,mul_nonneg (norm_nonneg (invC 0)) (norm_nonneg z)]
  let W := K*(1+N*M)*(N*M)
  have hW : 0≤W := by dsimp [W]; positivity
  have dL : ContinuousAt (deriv L) s := (hL.derivWithin (m:=0) (by norm_num)).continuousAt
  have eb : ∀ᶠ t in 𝓝 s,‖L t‖≤N := (hL.continuousAt.norm.eventually_lt continuousAt_const
    (show ‖L s‖<N by dsimp [N]; linarith [norm_nonneg (deriv L s)])).mono fun _ h=>h.le
  have ed : ∀ᶠ t in 𝓝 s,‖deriv L t‖≤N := (dL.norm.eventually_lt continuousAt_const
    (show ‖deriv L s‖<N by dsimp [N]; linarith [norm_nonneg (L s)])).mono fun _ h=>h.le
  have rate : ∀ᶠ t in 𝓝 s,∀z,0<f t z ∧ DifferentiableAt ℝ (fun u=>log (f u z)) t ∧
      |deriv (fun u=>log (f u z)) t|≤W*(1+‖z‖)^2 := by
    filter_upwards [hL.eventually (by simp),eb,ed] with t ht lt dt
    intro z
    let y := invC z
    let P := L t y
    let V := deriv L t y
    let D := fderiv ℝ (log ∘ k) P
    have H : HasDerivAt (fun u=>L u y) V t :=
      (apply ℝ Y y).hasFDerivAt.comp_hasDerivAt t (ht.differentiableAt one_ne_zero).hasDerivAt
    have hlog : HasDerivAt (fun u=>log (f u z)) (D V) t :=
      ((((hk P).log (hp P).ne').hasFDerivAt.comp_hasDerivAt t H).const_add (log (A z))).congr_of_eventuallyEq
        (Eventually.of_forall (fun u=>log_mul (hA z).ne' (hp _).ne'))
    have pnorm : ‖P‖≤N*M*(1+‖z‖) := (L t |>.le_opNorm y).trans
      (by simpa only [mul_assoc] using mul_le_mul lt (size z) (norm_nonneg y) hN)
    have vnorm : ‖V‖≤N*M*(1+‖z‖) := (deriv L t |>.le_opNorm y).trans
      (by simpa only [mul_assoc] using mul_le_mul dt (size z) (norm_nonneg y) hN)
    refine ⟨mul_pos (hA _) (hp _),hlog.differentiableAt,?_⟩
    rw [hlog.deriv,←Real.norm_eq_abs]
    calc
      ‖D V‖ ≤ ‖D‖*‖V‖ := D.le_opNorm _
      _ ≤ (K*((1+N*M)*(1+‖z‖)))*(N*M*(1+‖z‖)) :=
        mul_le_mul ((hgrad P).trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg z]) hK))
          vnorm (norm_nonneg _) (by positivity)
      _ = _ := by dsimp only [W]; ring
  obtain ⟨B',hB',h⟩ := V0903TimeLocalTail.actual f s hB hb hW hbase rate
  obtain ⟨D',hD',g',hg',hl⟩ := V0903TimeLocalTail.lower f s hD hg hW hlow rate
  refine ⟨B',hB',W,hW,D',hD',g',hg',?_⟩
  filter_upwards [hl,h] with t ht htu
  exact fun z=>⟨ht z,htu z⟩

end
end ColdStartV13.V0903TimeReadTail
#print axioms ColdStartV13.V0903TimeReadTail.local_read
