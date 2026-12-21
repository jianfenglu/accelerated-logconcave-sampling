import ColdStartV13.V13SignedAngularPackedObservationPrice
import ColdStartV13.V13SignedAngularInversePrice
import ColdStartV13.V13SignedAngularAffineInverse
open Set Filter Finset MeasureTheory
open scoped Topology ContDiff NNReal
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.V13GainPhysicalRows
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularPackedObservation ColdStartV13.SignedAngularInversePrice
open ColdStartV13.SignedAngularAffineInverse
namespace ColdStartV13.SignedAngularPackedInverse
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "X"=>E×(E×E)
local notation "D"=>V (Option Bool×ι)
local notation "Path"=>C(UnitInterval,E)

theorem pack_sq (p:X):‖packL p‖^2=‖p.1‖^2+‖p.2.1‖^2+‖p.2.2‖^2:=by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool]
  change (∑ i:ι,‖p.1 i‖^2)+((∑ i:ι,‖p.2.2 i‖^2)+(∑ i:ι,‖p.2.1 i‖^2))=_
  ring

theorem pack_norm_bound :‖(packL:X→L[ℝ]D)‖≤2:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro p
  have h₀:‖p.1‖^2≤‖p‖^2:=pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
  have h₁:‖p.2.1‖^2≤‖p‖^2:=pow_le_pow_left₀ (norm_nonneg _) ((le_max_left _ _).trans (le_max_right _ _)) _
  have h₂:‖p.2.2‖^2≤‖p‖^2:=pow_le_pow_left₀ (norm_nonneg _) ((le_max_right _ _).trans (le_max_right _ _)) _
  have hp:=pack_sq p
  by_contra! hn
  have HH:=pow_lt_pow_left₀ hn (by positivity : 0≤2*‖p‖) (by decide : 2≠0)
  nlinarith [sq_nonneg ‖p‖]

theorem unpack_norm_bound :‖(unpackL:D→L[ℝ]X)‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro p
  rw [one_mul]
  let q:=unpackL p
  change max ‖q.1‖ (max ‖q.2.1‖ ‖q.2.2‖)≤‖p‖
  have h:=pack_sq q
  rw [show packL q=p from pack_unpack p] at h
  have hh:0≤‖p‖:=norm_nonneg _
  exact max_le (by nlinarith [norm_nonneg q.1,sq_nonneg ‖q.2.1‖,sq_nonneg ‖q.2.2‖])
    (max_le (by nlinarith [norm_nonneg q.2.1,sq_nonneg ‖q.1‖,sq_nonneg ‖q.2.2‖])
      (by nlinarith [norm_nonneg q.2.2,sq_nonneg ‖q.1‖,sq_nonneg ‖q.2.1‖]))

theorem packed_chart_smooth (r t θ:ℝ) (Q:D→Path) (hQ:ContDiff ℝ ω Q) (u:UnitInterval):
    ContDiff ℝ ω (fun p=>packL (lifted r t θ (Q ∘ packL) u (unpackL p))):=by
  let K:=fun j:Bool=>(ContinuousMap.evalCLM ℝ u : C(UnitInterval,D)→L[ℝ]D).comp
    ((prefixCLM (V13OrderedGainGeometry.slope t θ j) (V13OrderedGainGeometry.slope_integrable t θ j)).comp
      (ImplicitRowKernelBlocks.mapPath (includeBlock (ι:=ι) (some j))))
  have hK(j:Bool):ContDiff ℝ ω (K j ∘ Q):=(K j).contDiff.comp hQ
  rw [show (fun p=>packL (lifted r t θ (Q ∘ packL) u (unpackL p)))=(fun p=>p-r • (K false (Q p)+K true (Q p)))
    from funext (packed_observation r t θ Q u)]
  exact contDiff_id.sub (((hK false).add (hK true)).const_smul r)

def packing : X ≃L[ℝ] D :=
  { toLinearEquiv :=
      { toLinearMap := packL.toLinearMap,
        invFun := unpackL,
        left_inv := unpack_pack,
        right_inv := pack_unpack },
    continuous_toFun := packL.continuous,
    continuous_invFun := unpackL.continuous }

theorem conj_inverse_aux {A:X→L[ℝ]X} (hI:A.IsInvertible):
    (packL.comp (A.comp unpackL) : D→L[ℝ]D).IsInvertible ∧
      (packL.comp (A.comp unpackL) : D→L[ℝ]D).inverse=packL.comp (A.inverse.comp unpackL):=by
  obtain ⟨L,rfl⟩:=hI
  let e : D ≃L[ℝ] D := packing.symm.trans (L.trans packing)
  have h : e.toContinuousLinearMap=packL.comp (L.toContinuousLinearMap.comp unpackL):=rfl
  constructor
  · exact ⟨e,h⟩
  · rw [←h,ContinuousLinearMap.inverse_equiv,ContinuousLinearMap.inverse_equiv]
    rfl

set_option maxHeartbeats 300000 in
theorem packed_inverse_base {r t θ:ℝ} (Q:D→Path) (hQ:ContDiff ℝ ω Q) (u:UnitInterval) (p:D)
    (hI:(fderiv ℝ (lifted r t θ (Q ∘ packL) u) (unpackL p)).IsInvertible)
    (hP:‖(fderiv ℝ (lifted r t θ (Q ∘ packL) u) (unpackL p)).inverse‖≤2):
    let Φ:=fun v=>packL (lifted r t θ (Q ∘ packL) u (unpackL v))
    (fderiv ℝ Φ p).IsInvertible ∧ ‖(fderiv ℝ Φ p).inverse‖≤4:=by
  intro Φ
  let P:X→X:=lifted r t θ (Q ∘ packL) u
  let A:X→L[ℝ]X:=fderiv ℝ P (unpackL p)
  have hPc:ContDiffAt ℝ 1 (Q ∘ packL) (unpackL p):=
    (hQ.comp (packL:X→L[ℝ]D).contDiff).contDiffAt.of_le (by simp)
  have hp:ContDiffAt ℝ 1 P (unpackL p):=
    contDiffAt_fst.prodMk (observe_smooth (n:=1) (r:=r) (t:=t) (θ:=θ) hPc u)
  have hE:HasFDerivAt (fun v:D=>P (unpackL v)) (A.comp unpackL) p:=
    (hp.differentiableAt one_ne_zero).hasFDerivAt.comp p (unpackL:D→L[ℝ]X).hasFDerivAt
  have hD:fderiv ℝ Φ p=packL.comp (A.comp unpackL):=
    ((packL:X→L[ℝ]D).hasFDerivAt.comp p hE).fderiv
  rw [hD]
  obtain ⟨hb,hc⟩:=conj_inverse_aux (A:=A) hI
  refine ⟨hb,?_⟩
  rw [hc]
  exact ((ContinuousLinearMap.opNorm_comp_le (packL:X→L[ℝ]D) (A.inverse.comp unpackL)).trans
    (mul_le_mul pack_norm_bound
      ((ContinuousLinearMap.opNorm_comp_le A.inverse unpackL).trans
        (mul_le_mul hP unpack_norm_bound (norm_nonneg _) (by norm_num)))
      (norm_nonneg _) (by norm_num))).trans_eq (by norm_num)
end
end ColdStartV13.SignedAngularPackedInverse
#print axioms ColdStartV13.SignedAngularPackedInverse.packed_inverse_base
