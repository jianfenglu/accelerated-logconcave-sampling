import ColdStartV13.VisitCoefficientLocalNativeLag
import ColdStartV13.VisitImpulseLocalInstantaneous
import ColdStartV13.VisitImpulsePhysicalTreeEntropyPlan
import ColdStartV13.VisitCoefficientBareOutputs


namespace ColdStartV13.VisitImpulseNativeNonzeroAdjoint
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientInitialPiola
open ColdStartV13.VisitCoefficientNativeTwoFields ColdStartV13.VisitCoefficientResidualMotion
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientZeroAdjoint
open ColdStartV13.ClockWeightedDivergence ColdStartV13.VisitCoefficientPairPiola
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitCoefficientFreshRefresh ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitProjectionWeights
open scoped RealInnerProductSpace
noncomputable section
variable {d m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "W" => V ι

/-- Compression of the real source adjoint, retaining its nonzero
momentum score contribution. The zero-coefficient identity is only
the special case in which the last contraction vanishes. -/
theorem compressed (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1)
    (e : Fin m→ℝ) (B : Y→ℝ) (T : Y→W) (P : Y→L[ℝ]W) (F : W→W→L[ℝ]W)
    (k : ι) (y : Y) (hT : DifferentiableAt ℝ T y) (hF : ContDiff ℝ 2 F)
    (hclosed : (fderiv ℝ T y).comp P.adjoint=P.comp P.adjoint) :
    residual μ β e B (Nrow T P F k) y=B y-gauss F P k (T y) (P y)+
      inner ℝ (lift e (z μ β (normalizedRead β e y))) (Nrow T P F k y) := by
  let g := phi F k
  let D := fderiv ℝ g (T y)
  let A := fderiv ℝ T y
  have hg := ((phi_smooth F hF k).differentiable (by decide) (T y)).hasFDerivAt
  have hd : fderiv ℝ (Nrow T P F k) y=P.adjoint.comp (D.comp A) :=
    (P.adjoint.hasFDerivAt.comp y (hg.comp y hT.hasFDerivAt)).fderiv
  have hi : inner ℝ y (Nrow T P F k y)=inner ℝ (P y) (g (T y)) := by
    change inner ℝ y (P.adjoint (g (T y)))=_
    exact P.adjoint_inner_right _ _
  have ht : divergence (Nrow T P F k) y=LinearMap.trace ℝ W ((D.comp (P.comp P.adjoint)).toLinearMap) := by
    unfold divergence
    rw [hd]
    change LinearMap.trace ℝ Y (P.adjoint.toLinearMap.comp (D.comp A).toLinearMap)=_
    rw [LinearMap.trace_comp_comm']
    change LinearMap.trace ℝ W ((D.comp (A.comp P.adjoint)).toLinearMap)=_
    rw [show A.comp P.adjoint=P.comp P.adjoint from hclosed]
  rw [VisitCoefficientResidualMotion.raw μ hβ,hi,ht,(lift e).adjoint_inner_right]
  unfold gauss
  change B y-(_-_-_)=B y-(inner ℝ (P y) (g (T y))-
    LinearMap.trace ℝ W ((D.comp (P.comp P.adjoint)).toLinearMap))+_
  ring

variable {p H : ℕ}
local notation "A" => ArraySpace (Total p H+1) d
local notation "J" => V (Option Bool×Fin d)

def putPair (j : Fin (size p H)) : (X×X)→L[ℝ]A :=
  (port (noise j).castSucc).comp (ContinuousLinearMap.fst ℝ X X)+
    (port (active j).castSucc).comp (ContinuousLinearMap.snd ℝ X X)

/-- The transpose of the true native local slot reading only inserts
its W and G components. This is the original adjoint on the actual
labels, with no center term. -/
theorem physical_adjoint (j : Fin (size p H)) (v : J) :
    (localP (d:=d) j).adjoint v=putPair j (R d v) := by
  let a := (noise j).castSucc
  let b := (active j).castSucc
  have ha : (readBlock (d:=d) a).adjoint=port a := by rw [←port_adj,ContinuousLinearMap.adjoint_adjoint]
  have hb : (readBlock (d:=d) b).adjoint=port b := by rw [←port_adj,ContinuousLinearMap.adjoint_adjoint]
  change (((includeBlock (some false)).comp (readBlock a))+
    ((includeBlock (some true)).comp (readBlock b))).adjoint v=_
  rw [map_add,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,inc_adj,inc_adj,ha,hb]
  rfl

/-- The native relative momentum covector on the two selected
local blocks, with the exact projected coefficient and read. -/
def pA (μ : Measure X) (β : ℝ) (e : Fin (Total p H+1)→ℝ) (j : Fin (size p H)) (y : A) :
    (X×X)→L[ℝ]ℝ :=
  (innerSL ℝ (lift e (z μ β (normalizedRead β e y)))).comp (putPair j)

theorem pair_contraction (μ : Measure X) (β : ℝ) (e : Fin (Total p H+1)→ℝ)
    (j : Fin (size p H)) (T : A→J) (F : J→J→L[ℝ]J) (k : Option Bool×Fin d) (y : A) :
    inner ℝ (lift e (z μ β (normalizedRead β e y))) (Nrow T (localP j) F k y)=
      pA μ β e j y (R d (phi F k (T y))) := by
  change inner ℝ (lift e (z μ β (normalizedRead β e y)))
      ((localP j).adjoint (phi F k (T y)))=_
  rw [physical_adjoint]
  rfl

end
end ColdStartV13.VisitImpulseNativeNonzeroAdjoint
#print axioms ColdStartV13.VisitImpulseNativeNonzeroAdjoint.compressed
#print axioms ColdStartV13.VisitImpulseNativeNonzeroAdjoint.physical_adjoint
#print axioms ColdStartV13.VisitImpulseNativeNonzeroAdjoint.pair_contraction


namespace ColdStartV13.VisitImpulseNativeLagFixture
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap Finset
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientLocalEndpoint
open ColdStartV13.VisitCoefficientLocalNativePrice ColdStartV13.VisitCoefficientLocalBarePoint
open ColdStartV13.VisitCoefficientNativeTwoFields ColdStartV13.VisitCoefficientLocalPiolaLift
open ColdStartV13.VisitCoefficientLocalZeroResidual ColdStartV13.VisitCoefficientLocalBareDirection
open ColdStartV13.VisitCoefficientLocalZeroFibre ColdStartV13.VisitCoefficientNativeChartData
open ColdStartV13.VisitCoefficientTableSelection ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.ComparisonTableTree ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitLocalLagTableEnergy
open ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.VisitLocalMomentumTableEnergy
open ColdStartV13.VisitCoefficientBareOutputs ColdStartV13.VisitCoefficientLocalBareRetained
open ColdStartV13.VisitCoefficientLocalNativeLag ColdStartV13.VisitCoefficientLocalPiolaLift
open ColdStartV13.VisitCoefficientLocalPiolaChart ColdStartV13.VisitCoefficientPairPiola
open ColdStartV13.VisitCoefficientZeroAdjoint ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitFreshPiola ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainLag
open ColdStartV13.VisitImpulseScheduledFibrePrice ColdStartV13.ClockLagDifferential
open scoped RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "W" => V (Option Bool×Fin d)

/-- The actual manuscript array covector before its fixed radius
normalization. Its inverse Jacobian is taken at the same frozen
centre and current pair as the coefficient bill. -/
def hhat (Θ : B→B) (pA : B→L[ℝ]ℝ) (z δ : B) : ℝ :=
  let N := fun w=>Ring.inverse (fderiv ℝ Θ w)-1
  referenceCovector (Θ z) δ-referenceCovector z δ-
    weightedAdjointPair (referenceCovector z) pA N z δ

/-- Each physical array coordinate of the original full local lag
bill is exactly the clock hhat_A evaluated on its radius-normalized
basis direction. The nonzero true momentum source contraction is
retained, and the differential acts on the selected raw pair. -/
theorem array_coordinate (C : Data d) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hp : 10≤p)
    (y : ArraySpace (Total C.p C.H+1) d) (side : Bool) (k : Fin d)
    (θ : X→B≃ᵐB) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let β := VisitCoefficientJointHessianPrice.gain p
    let e := full β (localRetained ζ j s 1)
    let α := center C.frame x i.val l y
    let z := (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
    let v := direction r (basisDir ((some side,k) : Option Bool×Fin d))
    (∀ x' z',θ x' z'=phi0 C.frame hr.1 hr.2 (u i a) (x',z')) →
      residual μ β e (nativeBare C u i a false .lag x (some side,k))
        (localN C u x i a false .lag (some side,k)) y =
      hhat (fun w=>phi0 C.frame hr.1 hr.2 (u i a) (α,w))
        (VisitImpulseNativeNonzeroAdjoint.pA μ β e j y) z v.2 := by
  intro l r hr j β e α z v hθ
  let k' : Option Bool×Fin d := (some side,k)
  let P := localP (d:=d) j
  let T := localT C x i a
  let F := mtx C u i a false .lag
  let B₀ := nativeBare C u i a false .lag x k'
  let ψ := fun y : X×B=>θ y.1 y.2
  let N := fun w : B=>Ring.inverse (fderiv ℝ (fun w=>phi0 C.frame hr.1 hr.2 (u i a) (α,w)) w)-1
  have hAA : 90≤C.A := by have := C.hA;omega
  have hForce (t : ℝ) (ht : 0<t) (_ht' : t≤1) : ContDiff ℝ 1 (C.frame.force t) :=
    (scheduled hAA C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc C.hlip C.x₀ C.hmode).2.1 t ht
  have hψEq : ψ=phi0 C.frame hr.1 hr.2 (u i a) := by
    funext y
    exact hθ y.1 y.2
  have hψ : Differentiable ℝ ψ := by
    rw [hψEq]
    exact (contDiff_snd.sub (correction_contDiff C.frame hr.1 hr.2 (u i a) hForce one_ne_zero)).differentiable
      one_ne_zero
  have hθfit : Matches C hr.1 hr.2 false (u i a) θ := by
    intro c w
    rw [hθ]
    change w-correction C.frame hr.1 hr.2 (u i a) (c,w)=
      w+VisitFreshLiteralPair.correction C.frame hr.1 hr.2 (times false (u i a)) c w
    rw [signed_correction C.frame hr.1 hr.2 (u i a).property c w,sub_neg_eq_add]
    rfl
  have hv0 : v.1=0 := by
    change projectBlock none (basisDir k')=0
    simp [k',projectBlock_basis]
  have hTape : VisitCoefficientPairPiola.tape F k' r α = fun w=>N w v.2 := by
    funext w
    have he : VisitCoefficientPairPiola.tape F k' r α w=(VisitFreshPiola.lift ψ (α,w) v).2-v.2 :=
      VisitCoefficientLocalPiolaChart.tape_eq C false hr.1 hr.2 (u i a) θ hθfit k' α w
    rw [he]
    change Ring.inverse (VisitFreshPiola.jac ψ (α,w))
        (v.2-fderiv ℝ ψ (α,w) (v.1,0))-v.2=_
    rw [VisitFreshPiola.jac_eq_fibre ψ hψ (α,w),show (fun w=>ψ (α,w))=
      (fun w=>phi0 C.frame hr.1 hr.2 (u i a) (α,w)) from funext (hθ α),
      hv0,show ((0:X),(0:B))=(0:X×B) from rfl,map_zero,sub_zero]
    rfl
  have hP : P y=slots z.1 z.2 := by simp only [P,localP,add_apply,ContinuousLinearMap.comp_apply,z,slots]
  have hTy : T y=Y0 r α z.1 z.2 := by
    change includeBlock none (r⁻¹ • α)+P y=_
    exact congrArg (fun q : W=>includeBlock none (r⁻¹ • α)+q) hP
  obtain ⟨hT,_,_,hclosed,_,_,_⟩ := VisitCoefficientNativeChartData.native C x r i.val l j
    (slot_at C i a) ζ β s 1
  have hCl : (fderiv ℝ T y).comp P.adjoint=P.comp P.adjoint := ContinuousLinearMap.ext (hclosed y)
  have hC := VisitImpulseNativeNonzeroAdjoint.compressed μ (physical_gain hp).2.2 e B₀ T P F k' y
    (hT.differentiable (by simp) y) (regular C u i a false .lag) hCl
  have hPa : inner ℝ (lift e (VisitCoefficientReadJets.z μ β (normalizedRead β e y)))
        (Nrow T P F k' y) =
        VisitImpulseNativeNonzeroAdjoint.pA μ β e j y (N z v.2) := by
    rw [VisitImpulseNativeNonzeroAdjoint.pair_contraction μ β e j T F k' y,hTy]
    have he := congrFun hTape z
    change R d (phi F k' (Y0 r α z.1 z.2))=N z v.2 at he
    rw [he]
  have hFit := (add_chart false C.frame hr.1 hr.2 (u i a) (α,z)).trans (hθfit α z).symm
  have hW : (localClock false C.frame hr.1 hr.2 α (u i a) (WithLp.toLp 2 z)).fst=
      (phi0 C.frame hr.1 hr.2 (u i a) (α,z)).1 := by
    exact congrArg Prod.fst (hFit.trans (hθ α z))
  have hG : (localClock false C.frame hr.1 hr.2 α (u i a) (WithLp.toLp 2 z)).snd=
      (phi0 C.frame hr.1 hr.2 (u i a) (α,z)).2 := by
    exact congrArg Prod.snd (hFit.trans (hθ α z))
  have hB : B₀ y=referenceCovector (phi0 C.frame hr.1 hr.2 (u i a) (α,z)) v.2-
      referenceCovector z v.2 := by
    change bareField C u i a false .lag α (marksCLM d (T y)) k'=_
    rw [hTy,refresh_marks]
    change lagPack d (lagB false C.frame hr.1 hr.2 α (u i a) (WithLp.toLp 2 z)) k'=_
    cases side
    · change lagPack d (lagB false C.frame hr.1 hr.2 α (u i a) (WithLp.toLp 2 z)) (some false,k)=_
      rw [(lagPack_coordinate _ k).2.1]
      simp only [v,VisitCoefficientLocalPiolaLift.direction,VisitCoefficientPairPiola.R,projectBlock_basis,
        ContinuousLinearMap.prod_apply]
      simp [lagB,VisitLocalLagTableEnergy.gain,hW,referenceCovector,basisDir,
        EuclideanSpace.inner_single_right]
      all_goals ring
    · change lagPack d (lagB false C.frame hr.1 hr.2 α (u i a) (WithLp.toLp 2 z)) (some true,k)=_
      rw [(lagPack_coordinate _ k).2.2]
      simp only [v,VisitCoefficientLocalPiolaLift.direction,VisitCoefficientPairPiola.R,projectBlock_basis,
        ContinuousLinearMap.prod_apply]
      simp [lagB,hG,referenceCovector,basisDir,EuclideanSpace.inner_single_right]
      all_goals ring
  have hGa := VisitCoefficientPairPiola.compressed j F (regular C u i a false .lag) k' r α z
  change residual μ β e B₀ (Nrow T P F k') y=_
  rw [hC,hPa,hB,hTy,hP,hGa,hTape]
  unfold hhat weightedAdjointPair rowDivergence
  change _=referenceCovector (phi0 C.frame hr.1 hr.2 (u i a) (α,z)) v.2-
    referenceCovector z v.2-
    (referenceCovector z (N z v.2)-VisitImpulseNativeNonzeroAdjoint.pA μ β e j y (N z v.2)-
      LinearMap.trace ℝ B (fderiv ℝ (fun w=>N w v.2) z).toLinearMap)
  have hRef : referenceCovector z (N z v.2)=inner ℝ z.1 (N z v.2).1+
      inner ℝ z.2 (N z v.2).2 := rfl
  rw [hRef]
  ring

end
end ColdStartV13.VisitImpulseNativeLagFixture
#print axioms ColdStartV13.VisitImpulseNativeLagFixture.array_coordinate


namespace ColdStartV13.VisitImpulseNativeLagEnergy
open Finset MeasureTheory ContinuousLinearMap InnerProductSpace WithLp
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitLocalMomentumTableEnergy ColdStartV13.VisitCoefficientBareOutputs
open ColdStartV13.VisitCoefficientLocalPiolaLift ColdStartV13.VisitCoefficientPairPiola
open scoped RealInnerProductSpace ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- The exact original row basis is Euclidean in its W/G coordinates.
A mark on the actual normalized direction is the corresponding
coordinate of the radius-scaled Riesz vector. -/
theorem coordinate (h : B→L[ℝ]ℝ) (r : ℝ) (b : Bool) (k : Fin d) :
    let E := prodContinuousLinearEquiv 2 ℝ X X
    let a := (toDual ℝ (Marks X)).symm (h.comp E.toContinuousLinearMap)
    h (direction r (basisDir ((some b,k):Option Bool×Fin d))).2 =
      marksPack d (r⁻¹ • a) (some b,k) := by
  intro E a
  let v := direction r (basisDir ((some b,k):Option Bool×Fin d))
  have ha : (toDual ℝ (Marks X)) a=h.comp E.toContinuousLinearMap :=
    (toDual ℝ (Marks X)).apply_symm_apply _
  have hE : E (WithLp.toLp 2 v.2)=v.2 := rfl
  have hh : h v.2=inner ℝ a (WithLp.toLp 2 v.2) := by
    change h v.2=(toDual ℝ (Marks X) a) (WithLp.toLp 2 v.2)
    rw [ha,comp_apply]
    exact congrArg h hE.symm
  change h v.2=_
  rw [hh,WithLp.prod_inner_apply]
  cases b
  · rw [(marksPack_coordinate _ k).2.1]
    simp only [v,direction,R,projectBlock_basis,ContinuousLinearMap.prod_apply,Prod.smul_fst,Prod.smul_snd]
    simp [basisDir,real_inner_smul_right,EuclideanSpace.inner_single_right]
  · rw [(marksPack_coordinate _ k).2.2]
    simp only [v,direction,R,projectBlock_basis,ContinuousLinearMap.prod_apply,Prod.smul_fst,Prod.smul_snd]
    simp [basisDir,real_inner_smul_right,EuclideanSpace.inner_single_right]

/-- The same Hilbert array mark is bounded by the full original
squared lag bill, dropping only its nonnegative position row. -/
theorem bound (h : B→L[ℝ]ℝ) (r : ℝ) (L : Option Bool×Fin d→ℝ)
    (he : ∀ b k,L (some b,k)=h (direction r (basisDir ((some b,k):Option Bool×Fin d))).2) :
    let E := prodContinuousLinearEquiv 2 ℝ X X
    ‖r⁻¹ • h.comp E.toContinuousLinearMap‖^2≤∑ k,(L k)^2 := by
  intro E
  let a := (toDual ℝ (Marks X)).symm (h.comp E.toContinuousLinearMap)
  have ha : (toDual ℝ (Marks X)) a=h.comp E.toContinuousLinearMap :=
    (toDual ℝ (Marks X)).apply_symm_apply _
  have hn : ‖h.comp E.toContinuousLinearMap‖=‖a‖ := by rw [←ha,(toDual ℝ (Marks X)).norm_map]
  have hNorm : ‖r⁻¹ • h.comp E.toContinuousLinearMap‖=‖r⁻¹ • a‖ := by rw [norm_smul,norm_smul,hn]
  rw [hNorm,←marksPack_energy]
  apply Finset.sum_le_sum
  rintro ⟨_|b,k⟩ _
  · rw [(marksPack_coordinate _ k).1,zero_pow (by norm_num : (2:ℕ)≠0)]
    exact sq_nonneg _
  · rw [he b k,coordinate h r b k]

end
end ColdStartV13.VisitImpulseNativeLagEnergy
#print axioms ColdStartV13.VisitImpulseNativeLagEnergy.coordinate
#print axioms ColdStartV13.VisitImpulseNativeLagEnergy.bound

