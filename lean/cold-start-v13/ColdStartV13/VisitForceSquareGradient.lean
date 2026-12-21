import ColdStartV13.VisitGradientDivergence
import ColdStartV13.VisitObservationScoreJacobian
import ColdStartV13.VisitSpatialFluxEnergy
namespace ColdStartV13.VisitForceSquareGradient
open MeasureTheory ProbabilityTheory Finset Set Filter InnerProductSpace
open ColdStartV13.VisitObservationBochner ColdStartV13.VisitObservationBochnerClosure ColdStartV13.ForceMixing
open ColdStartV13.VisitSpatialJetEnergy ColdStartV13.VisitSpatialFluxEnergy ColdStartV13.VisitObservationScoreJacobian
open ColdStartV13.VisitGradientDivergence ColdStartV13.GaussianSobolev ColdStartV13.GaussianObservation
open ColdStartV13.GibbsCurvature ColdStartV13.CurvatureBridge ColdStartV13.GainActualForwardClock
open private ColdStartV13.VisitSpatialFluxEnergy.entry_deriv ColdStartV13.VisitSpatialFluxEnergy.cons_sum_aux from ColdStartV13.VisitSpatialFluxEnergy
open private ColdStartV13.VisitSpatialFluxEnergy.entry_smooth from ColdStartV13.VisitSpatialFluxEnergy
open scoped ContDiff Topology NNReal
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι


omit [DecidableEq ι] in
/-- Gradient energy of the matrix square from the row action bounds on
the first two tensors, not from entrywise or full Hilbert--Schmidt
bounds on the operator. -/
theorem square_row_algebra {A:ι→ι→ℝ} {T:ι→ι→ι→ℝ} {C D:ℝ}
    (hC:0≤C) (hD:0≤D)
    (hA:∀ v:ι→ℝ, (∑ i,(∑ j,A j i*v j)^2)≤C*(∑ j,(v j)^2))
    (hT:∀ v:ι→ℝ, (∑ l,∑ i,(∑ j,T j l i*v j)^2)≤D*(∑ j,(v j)^2))
    (u:ι→ℝ) :
    let N:=∑ j,(u j)^2
    let w:=fun j=>∑ k,A k j*u k
    let S:=fun l j=>∑ k,T k l j*u k
    (∑ i,(∑ j,A j i*w j)^2) ≤ C^2*N ∧
    (∑ l,∑ i, ((∑ j,T j l i*w j)+(∑ j,A j i*S l j))^2)≤4*C*D*N := by
  intro N w S
  have hw : (∑ j,(w j)^2)≤C*N := hA u
  have hS : (∑ l,∑ j,(S l j)^2)≤D*N := hT u
  constructor
  · exact (hA w).trans ((mul_le_mul_of_nonneg_left hw hC).trans_eq (by ring))
  let x := fun l i=>∑ j,T j l i*w j
  let y := fun l i=>∑ j,A j i*S l j
  have hx : (∑ l,∑ i,(x l i)^2)≤ D*(C*N) := (hT w).trans (mul_le_mul_of_nonneg_left hw hD)
  have hy : (∑ l,∑ i,(y l i)^2)≤C*(D*N) := by
    have h := Finset.sum_le_sum (s:=univ) (fun l _=>hA (S l))
    rw [←Finset.mul_sum] at h
    exact h.trans (mul_le_mul_of_nonneg_left hS hC)
  have h := Finset.sum_le_sum (s:=univ) (fun l _=>Finset.sum_le_sum (s:=univ) (fun i _=>
    show (x l i+y l i)^2 ≤ 2*((x l i)^2+(y l i)^2) by nlinarith only [sq_nonneg (x l i-y l i)]))
  simp only [←Finset.mul_sum,Finset.sum_add_distrib] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add hx hy) (by norm_num:0≤(2:ℝ))).trans_eq (by ring))

private def oneWord (j:ι) : Fin 1→ι := fun _=>j
private def twoWord (l i:ι) : Fin 2→ι := Fin.cons l (oneWord i)
omit [DecidableEq ι] in
private theorem all_one (q:(Fin 1→ι)→ℝ) : (∑ j,q (oneWord j))=∑ I,q I := by
  exact (Equiv.funUnique (Fin 1) ι).symm.sum_comp q
omit [DecidableEq ι] in
private theorem all_two (q:(Fin 2→ι)→ℝ) : (∑ l,∑ i,q (twoWord l i))=∑ I,q I := by
  rw [sum_comm]
  unfold twoWord
  rw [all_one (fun I:Fin 1→ι=>∑ l,q (Fin.cons l I))]
  exact ColdStartV13.VisitSpatialFluxEnergy.cons_sum_aux q
private theorem entry_linear (f:E→E) (X:E) (t:ℝ) {m:ℕ} (I:Fin m→ι) (z:E) (v:ι→ℝ) :
    (∑ j,entry f X t (basisDir j) I z*v j)=entry f X t (WithLp.toLp 2 v) I z := by
  let y := (iteratedFDeriv ℝ m f (X+t • z)) (fun i=>basisDir (I i))
  have h (j:ι) : entry f X t (basisDir j) I z=y j := by
    change inner ℝ (basisDir j) y=_
    simp [basisDir,EuclideanSpace.inner_single_left]
  simp_rw [h]
  change (∑ j,y j*v j)=inner ℝ (WithLp.toLp 2 v) y
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]

/-- Pointwise energy for the squared force-Jacobian row and its full true
spatial gradient. The estimate is uniform in both observation and prior
centre, with no extra d in the tested row. -/
theorem actual_squared_jacobian {U:E→ℝ} {κ:ℝ} {a:ℝ≥0}
    (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (X:E) {s:ℝ} (hs:0<s) (t:ℝ) (z e:E) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F s
    let c := fun m:ℕ=>(m.factorial:ℝ)*(a:ℝ)*2^m*s/s^m
    let A := fun (k i:ι)=>entry f X t (basisDir k) (oneWord i)
    let w := fun i=>entry f X t e (oneWord i)
    let B := fun i (p:E)=>∑ j,A j i p*w j p
    (∑ i,(B i z)^2)≤(c 1)^4*‖e‖^2 ∧
    (∑ l,∑ i,(partialD l (B i) z)^2)≤t^2*(4*(c 1)^2*(c 2)^2*‖e‖^2) := by
  intro F f c A w B
  let T := fun (k l i:ι)=>entry f X t (basisDir k) (twoWord l i) z
  have hf : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.2; intro y
    have h := contDiffOn_infty.2 (fun m=>actual_meanForce_joint_smooth hk (show 0<(a:ℝ) from ha) hU hsc hLip x₀ hmode m)
    exact (h.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show (s,y)∈Ioi (0:ℝ) ×ˢ (univ:Set E) from ⟨hs,trivial⟩))).comp y
      (contDiffAt_const.prodMk contDiffAt_id)
  have cap (v:ι→ℝ) (m:ℕ) (hm:0<m) : (∑ I:Fin m→ι,(entry f X t (WithLp.toLp 2 v) I z)^2)≤(c m)^2*(∑ k,(v k)^2) := by
    have h := actual_spatial_row_energy hk ha hU hsc hLip x₀ hmode hs (X+t • z) (WithLp.toLp 2 v) hm
    rw [EuclideanSpace.real_norm_sq_eq] at h
    exact h
  have hA (v:ι→ℝ) : (∑ i,(∑ j,A j i z*v j)^2)≤(c 1)^2*(∑ j,(v j)^2) := by
    change (∑ i,(∑ j,entry f X t (basisDir j) (oneWord i) z*v j)^2)≤_
    simp_rw [entry_linear]
    rw [all_one (fun I=>(entry f X t (WithLp.toLp 2 v) I z)^2)]
    exact cap v 1 (by decide)
  have hT (v:ι→ℝ) : (∑ l,∑ i,(∑ j,T j l i*v j)^2)≤(c 2)^2*(∑ j,(v j)^2) := by
    change (∑ l,∑ i,(∑ j,entry f X t (basisDir j) (twoWord l i) z*v j)^2)≤_
    simp_rw [entry_linear]
    rw [all_two (fun I=>(entry f X t (WithLp.toLp 2 v) I z)^2)]
    exact cap v 2 (by decide)
  let S := fun l j=>entry f X t e (twoWord l j) z
  have hw (i:ι) : (∑ j,A j i z*e j)=w i z := entry_linear f X t (oneWord i) z (fun j=>e j)
  have hS (l i:ι) : (∑ j,T j l i*e j)=S l i := entry_linear f X t (twoWord l i) z (fun j=>e j)
  have hh := square_row_algebra (sq_nonneg (c 1)) (sq_nonneg (c 2)) hA hT (fun j=>e j)
  dsimp only at hh
  simp only [hw,hS,←EuclideanSpace.real_norm_sq_eq e] at hh
  refine ⟨hh.1.trans_eq (by ring),?_⟩
  have DE (u:E) (i l:ι) : partialD l (entry f X t u (oneWord i)) z=t*entry f X t u (twoWord l i) z :=
    ColdStartV13.VisitSpatialFluxEnergy.entry_deriv hf X t u _ l z
  have hd (u:E) (i:ι) : DifferentiableAt ℝ (entry f X t u (oneWord i)) z := by
    exact (ColdStartV13.VisitSpatialFluxEnergy.entry_smooth hf X t u _).differentiable (by norm_num) z
  have hB (l i:ι) : partialD l (B i) z=t*((∑ j,T j l i*w j z)+(∑ j,A j i z*S l j)) := by
    change fderiv ℝ (fun p:E=>∑ j,A j i p*w j p) z (basisDir l)=_
    have HA (j:ι) : DifferentiableAt ℝ (fun p:E=>A j i p*w j p) z := (hd (basisDir j) i).mul (hd e j)
    rw [fderiv_fun_sum (u:=univ) (fun j _=>HA j),_root_.sum_apply]
    have hmul (j:ι) : fderiv ℝ (fun p=>A j i p*w j p) z (basisDir l)=
        t*(T j l i*w j z+A j i z*S l j) := by
      rw [fderiv_fun_mul (hd (basisDir j) i) (hd e j)]
      change A j i z*partialD l (entry f X t e (oneWord j)) z +
        w j z*partialD l (entry f X t (basisDir j) (oneWord i)) z=_
      rw [DE,DE];dsimp only [T,S];ring
    simp_rw [hmul];rw [←Finset.mul_sum,sum_add_distrib]
  simp_rw [hB,mul_pow]
  simp only [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hh.2 (sq_nonneg _)

end
end ColdStartV13.VisitForceSquareGradient
#print axioms ColdStartV13.VisitForceSquareGradient.actual_squared_jacobian

