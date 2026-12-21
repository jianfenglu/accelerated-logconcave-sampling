import ColdStartV13.V13GainBoundedInverse
import ColdStartV13.ImplicitRowLinearSplit
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Exact physical zeroth C split on the gain path

The inverse here is computed from the actual signed prefix
integral of dotg B, not handed in as an independent operator.
The order of the adjoints in the source Appendix A is retained.
The endpoint gain tangent is normalized by rho² before assembly.
-/
namespace ColdStartV13.V13GainPhysicalC

open ContinuousLinearMap MeasureTheory Set Finset
open ColdStartV13.V13GainBoundedInverse
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowLinearSplit
open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML
open scoped Topology ContDiff

noncomputable section

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The exact input-coordinate correction from the signed prefix. -/
def prefixOperator (μ : Measure ℝ) (r : ℝ)
    (dg : ℝ→E→L[ℝ]G) (B : ℝ→G→L[ℝ]E) (s : ℝ) : G→L[ℝ]G :=
  r • ∫ t in Iic s,(dg t).comp (B t) ∂μ

/-- Inverse Jacobian candidate computed from the same prefix force. -/
def prefixInverse (μ : Measure ℝ) (r : ℝ)
    (dg : ℝ→E→L[ℝ]G) (B : ℝ→G→L[ℝ]E) (s : ℝ) : G→L[ℝ]G :=
  Ring.inverse (1-prefixOperator μ r dg B s)

/-- Signed skew coefficient for the actual ordered gain legs. -/
def skew (h dg : E→L[ℝ]G) (H : E→L[ℝ]E) : G→L[ℝ]G :=
  h.comp (H.comp dg.adjoint) - dg.comp (H.comp h.adjoint)

def skewRead (J : G→L[ℝ]G) (S : G→L[ℝ]G) : G→L[ℝ]G :=
  J.comp (S.comp J.adjoint)

/-- Source C with the second term integrated on both legs together.
Choosing h=the actual gain tangent/rho² gives exactly C/rho². -/
def coefficient (μ : Measure ℝ) (r : ℝ) (e₀ h : E→L[ℝ]G)
    (dg : ℝ→E→L[ℝ]G) (B : ℝ→G→L[ℝ]E) (H : ℝ→E→L[ℝ]E) :
    G→L[ℝ]G :=
  let J := prefixInverse μ r dg B
  (J 1).comp (e₀.comp (h.adjoint.comp (J 1).adjoint)) +
    r^2 • ∫ t,skewRead (J t) (skew h (dg t) (H t)) ∂μ

private theorem three_norm {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : W→L[ℝ]U) (b : V→L[ℝ]W) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (c : X→L[ℝ]V) :
    ‖a.comp (b.comp c)‖≤‖a‖*(‖b‖*‖c‖) :=
  (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))

omit [CompleteSpace E] [CompleteSpace G] in
theorem prefixOperator_norm_le {μ : Measure ℝ} {r A M : ℝ}
    (hr : 0≤r) (hA : 0≤A)
    (dg : ℝ→E→L[ℝ]G) (B : ℝ→G→L[ℝ]E) (s : ℝ)
    (hi : Integrable (fun t=>‖dg t‖) μ)
    (hm : (∫ t,‖dg t‖ ∂μ)≤M)
    (hB : ∀ t,‖B t‖≤A)
    (hF : AEStronglyMeasurable (fun t=>(dg t).comp (B t)) (μ.restrict (Iic s))) :
    ‖prefixOperator μ r dg B s‖ ≤ r*A*M := by
  have hp (t : ℝ) : ‖(dg t).comp (B t)‖≤A*‖dg t‖ :=
    (opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left (hB t) (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hin : Integrable (fun t=>(dg t).comp (B t)) (μ.restrict (Iic s)) :=
    ((hi.restrict).const_mul A).mono' hF (Filter.Eventually.of_forall hp)
  rw [prefixOperator,norm_smul,Real.norm_of_nonneg hr,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr
  calc
    _ ≤ ∫ t in Iic s,‖(dg t).comp (B t)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Iic s,A*‖dg t‖ ∂μ :=
      integral_mono hin.norm (hi.restrict.const_mul A) hp
    _ = A*(∫ t in Iic s,‖dg t‖ ∂μ) := integral_const_mul _ _
    _ ≤ A*M := mul_le_mul_of_nonneg_left
      ((integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun _=>norm_nonneg _) hi).trans hm) hA

omit [CompleteSpace E] in
theorem prefixInverse_norm_le_two {μ : Measure ℝ} {r a : ℝ}
    (hr : 0≤r) (hr₁ : r≤1) (ha : 0≤a) (ha₁ : a≤1/128)
    (dg : ℝ→E→L[ℝ]G) (B : ℝ→G→L[ℝ]E)
    (hi : Integrable (fun t=>‖dg t‖) μ)
    (hm : (∫ t,‖dg t‖ ∂μ)≤2)
    (hB : ∀ t,‖B t‖≤32*a*r)
    (hF : ∀ s,AEStronglyMeasurable (fun t=>(dg t).comp (B t)) (μ.restrict (Iic s)))
    (s : ℝ) : ‖prefixInverse μ r dg B s‖≤2 := by
  have h₀ : ∀ s,‖prefixOperator μ r dg B s‖≤1/2 := by
    intro s
    have h := prefixOperator_norm_le hr (by positivity) dg B s hi hm hB (hF s)
    calc
      _ ≤ r*(32*a*r)*2 := h
      _ ≤ 1*(32*(1/128:ℝ)*1)*2 := by gcongr
      _ = _ := by norm_num
  exact J_norm_le_two (prefixOperator μ r dg B) s (h₀ s) norm_id_le

private theorem skewRead_norm (j S : G→L[ℝ]G) (hj : ‖j‖≤2) :
    ‖skewRead j S‖≤4*‖S‖ := calc
  _ ≤ ‖j‖*(‖S‖*‖j.adjoint‖) := three_norm j S j.adjoint
  _ = ‖j‖*(‖S‖*‖j‖) := by rw [LinearIsometryEquiv.norm_map]
  _ ≤ 2*(‖S‖*2) := by gcongr
  _ = _ := by ring

private theorem skew_norm (h dg : E→L[ℝ]G) (H : E→L[ℝ]E) {a b : ℝ}
    (ha : 0≤a) (hH : ‖H‖≤a) (hh : ‖h‖≤b) :
    ‖skew h dg H‖≤2*a*b*‖dg‖ := calc
  _ ≤ ‖h.comp (H.comp dg.adjoint)‖+‖dg.comp (H.comp h.adjoint)‖ := norm_sub_le _ _
  _ ≤ ‖h‖*(‖H‖*‖dg.adjoint‖)+‖dg‖*(‖H‖*‖h.adjoint‖) :=
    add_le_add (three_norm h H dg.adjoint) (three_norm dg H h.adjoint)
  _ = ‖h‖*(‖H‖*‖dg‖)+‖dg‖*(‖H‖*‖h‖) := by simp only [LinearIsometryEquiv.norm_map]
  _ ≤ b*(a*‖dg‖)+‖dg‖*(a*b) := by have hb := (norm_nonneg h).trans hh; gcongr
  _ = _ := by ring

set_option maxHeartbeats 500000 in
/-- The physical norm of the exact ordered gain expression. H is
the physical smoothed-force Hessian and B is the derivative of
the same readout. Inputs here are the primitive norm certificates,
not a hypothesized norm of C or of the inverse. -/
theorem coefficient_norm_le_five {μ : Measure ℝ} {r a b : ℝ}
    (hr : 0≤r) (hr₁ : r≤1) (ha : 0≤a) (ha₁ : a≤1/128) (hb : 0≤b)
    (e₀ h : E→L[ℝ]G) (he₀ : ‖e₀‖≤1) (hh : ‖h‖≤b)
    (dg : ℝ→E→L[ℝ]G) (B : ℝ→G→L[ℝ]E) (H : ℝ→E→L[ℝ]E)
    (hi : Integrable (fun t=>‖dg t‖) μ)
    (hm : (∫ t,‖dg t‖ ∂μ)≤2)
    (hB : ∀ t,‖B t‖≤32*a*r) (hH : ∀ t,‖H t‖≤a)
    (hF : ∀ s,AEStronglyMeasurable (fun t=>(dg t).comp (B t)) (μ.restrict (Iic s)))
    (hC : AEStronglyMeasurable (fun t=>skewRead (prefixInverse μ r dg B t)
      (skew h (dg t) (H t))) μ) :
    ‖coefficient μ r e₀ h dg B H‖≤5*b := by
  let J := prefixInverse μ r dg B
  let T := fun t=>skewRead (J t) (skew h (dg t) (H t))
  have hJ (t : ℝ) : ‖J t‖≤2 := prefixInverse_norm_le_two hr hr₁ ha ha₁ dg B hi hm hB hF t
  have hJ1 := hJ 1
  have hp (t : ℝ) : ‖T t‖≤(8*a*b)*‖dg t‖ := calc
    _ ≤ 4*‖skew h (dg t) (H t)‖ := skewRead_norm (J t) _ (hJ t)
    _ ≤ 4*(2*a*b*‖dg t‖) :=
      mul_le_mul_of_nonneg_left (skew_norm h (dg t) (H t) ha (hH t) hh) (by norm_num)
    _ = _ := by ring
  have hI : Integrable T μ := (hi.const_mul _).mono' hC (Filter.Eventually.of_forall hp)
  have hM : ‖∫ t,T t ∂μ‖≤16*a*b := calc
    _ ≤ ∫ t,‖T t‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ t,(8*a*b)*‖dg t‖ ∂μ := integral_mono hI.norm (hi.const_mul _) hp
    _ ≤ (8*a*b)*2 := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring
  have h0 : ‖(J 1).comp (e₀.comp (h.adjoint.comp (J 1).adjoint))‖≤4*b := calc
    _ ≤ ‖J 1‖*(‖e₀‖*‖h.adjoint.comp (J 1).adjoint‖) := three_norm _ _ _
    _ ≤ ‖J 1‖*(‖e₀‖*(‖h.adjoint‖*‖(J 1).adjoint‖)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖J 1‖*(‖e₀‖*(‖h‖*‖J 1‖)) := by simp only [LinearIsometryEquiv.norm_map]
    _ ≤ 2*(1*(b*2)) := by gcongr
    _ = _ := by ring
  change ‖(J 1).comp (e₀.comp (h.adjoint.comp (J 1).adjoint)) + r^2 • ∫ t,T t ∂μ‖ ≤ _
  calc
    _ ≤ ‖(J 1).comp (e₀.comp (h.adjoint.comp (J 1).adjoint))‖ +
      ‖r^2 • ∫ t,T t ∂μ‖ := norm_add_le _ _
    _ ≤ 4*b+(r^2)*(16*a*b) := by
      rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
      exact add_le_add h0 (mul_le_mul_of_nonneg_left hM (sq_nonneg _))
    _ ≤ 4*b+1*(16*(1/128:ℝ)*b) := by gcongr; exact pow_le_one₀ hr hr₁
    _ ≤ _ := by linarith

/-- Rectangular Gaussian selection keeps exactly the Hilbert norm.
The two index sets need not have the same cardinality. -/
theorem rectangular_splitBound {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]
    (L : V K→L[ℝ]V I) : splitBound (fun i j=>L (basisDir j) i) ‖L‖ := by
  intro u v
  let X : V I := WithLp.toLp 2 u
  let Y : V K := WithLp.toLp 2 v
  have hy (i : I) : action (fun i j=>L (basisDir j) i) v i = L Y i := by
    let π := PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) i
    have h := congrArg (π.comp L) (ColdStartV13.ImplicitRowStarCML.basisDir_sum Y)
    simpa only [π,Y,WithLp.ofLp_toLp,ContinuousLinearMap.comp_apply,map_sum,map_smul,
      PiLp.proj_apply,smul_eq_mul,action,mul_comm] using h
  have he : (∑ i,u i*action (fun i j=>L (basisDir j) i) v i) = inner ℝ X (L Y) := by
    simp only [hy,PiLp.inner_apply,Real.inner_apply,X]
  rw [he,show Real.sqrt (energy u)=‖X‖ from sqrt_energy_eq_norm X,
    show Real.sqrt (energy v)=‖Y‖ from sqrt_energy_eq_norm Y]
  calc
    _ ≤ ‖X‖*‖L Y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖X‖*(‖L‖*‖Y‖) := mul_le_mul_of_nonneg_left (L.le_opNorm Y) (norm_nonneg _)
    _ = _ := by ring

/-- The first C split itself, on the true Gaussian columns chosen
by any Euclidean isometric inclusion, from the physical formula. -/
theorem coefficient_gaussian_split_zero {I Z : Type*}
    [Fintype I] [Fintype Z] [DecidableEq Z] {μ : Measure ℝ} {r a b : ℝ}
    (hr : 0≤r) (hr₁ : r≤1) (ha : 0≤a) (ha₁ : a≤1/128) (hb : 0≤b)
    (e₀ h : E→L[ℝ]V I) (he₀ : ‖e₀‖≤1) (hh : ‖h‖≤b)
    (dg : ℝ→E→L[ℝ]V I) (B : ℝ→V I→L[ℝ]E) (H : ℝ→E→L[ℝ]E)
    (hi : Integrable (fun t=>‖dg t‖) μ)
    (hm : (∫ t,‖dg t‖ ∂μ)≤2)
    (hB : ∀ t,‖B t‖≤32*a*r) (hH : ∀ t,‖H t‖≤a)
    (hF : ∀ s,AEStronglyMeasurable (fun t=>(dg t).comp (B t)) (μ.restrict (Iic s)))
    (hC : AEStronglyMeasurable (fun t=>skewRead (prefixInverse μ r dg B t)
      (skew h (dg t) (H t))) μ)
    (G : V Z→L[ℝ]V I) (hG : ‖G‖≤1) :
    splitBound (fun i k=>coefficient μ r e₀ h dg B H (G (basisDir k)) i) (5*b) := by
  let C := coefficient μ r e₀ h dg B H
  have hn := coefficient_norm_le_five hr hr₁ ha ha₁ hb e₀ h he₀ hh dg B H hi hm hB hH hF hC
  have hN : ‖C.comp G‖≤5*b := calc
    _ ≤ ‖C‖*‖G‖ := opNorm_comp_le _ _
    _ ≤ (5*b)*1 := mul_le_mul hn hG (norm_nonneg _) (by positivity)
    _ = _ := mul_one _
  intro u v
  exact (rectangular_splitBound (C.comp G) u v).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hN (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))


/-- The source construction is linear in the gain tangent: inserting
h/rho² into every occurrence is exactly the normalization C/rho². -/
theorem coefficient_tangent_smul (μ : Measure ℝ) (r c : ℝ) (e₀ h : E→L[ℝ]G)
    (dg : ℝ→E→L[ℝ]G) (B : ℝ→G→L[ℝ]E) (H : ℝ→E→L[ℝ]E) :
    coefficient μ r e₀ (c • h) dg B H=c • coefficient μ r e₀ h dg B H := by
  have hadj : (c • h).adjoint=c • h.adjoint := by
    rw [map_smulₛₗ]
    rfl
  have hS (t : ℝ) : skew (c • h) (dg t) (H t)= c • skew h (dg t) (H t) := by
    ext1 x
    simp [skew,hadj,smul_sub]
  have hR (t : ℝ) : skewRead (prefixInverse μ r dg B t) (skew (c • h) (dg t) (H t))
      =c • skewRead (prefixInverse μ r dg B t) (skew h (dg t) (H t)) := by
    rw [hS]
    ext1 x
    simp [skewRead]
  unfold coefficient
  simp only [hR,hadj,integral_smul,smul_add,smul_smul]
  rw [mul_comm (r^2) c]
  congr 1
  ext1 x
  simp

/-- Recover the ordinary operator norm directly from the exact
matrix split, without replacing it by a Hilbert--Schmidt norm. -/
theorem opNorm_le_of_rectangular_split {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]
    (L : V K→L[ℝ]V I) {c : ℝ} (hc : 0≤c)
    (h : splitBound (fun i j=>L (basisDir j) i) c) : ‖L‖≤c := by
  apply opNorm_le_bound _ hc
  intro v
  let u := L v
  have hy (i : I) : action (fun i j=>L (basisDir j) i) (fun j=>v j) i = u i := by
    let π := PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) i
    have h := congrArg (π.comp L) (ColdStartV13.ImplicitRowStarCML.basisDir_sum v)
    simpa only [π,u,ContinuousLinearMap.comp_apply,map_sum,map_smul,
      PiLp.proj_apply,smul_eq_mul,action,mul_comm] using h
  have hh := h (fun i=>u i) (fun j=>v j)
  simp only [hy] at hh
  have h₁ : (∑ i,u i*u i)=energy (fun i=>u i) := by simp [energy,pow_two]
  have h₂ : energy (fun i=>u i)=‖u‖^2 := by
    rw [← sqrt_energy_eq_norm,Real.sq_sqrt (energy_nonneg _)]
  rw [h₁,abs_of_nonneg (energy_nonneg _),sqrt_energy_eq_norm,sqrt_energy_eq_norm,h₂] at hh
  rcases eq_or_lt_of_le (norm_nonneg u) with hzero | hpos
  · rw [show ‖L v‖=0 from hzero.symm]
    positivity
  · change ‖u‖≤c*‖v‖
    exact le_of_mul_le_mul_left (by nlinarith) hpos

end
end ColdStartV13.V13GainPhysicalC
