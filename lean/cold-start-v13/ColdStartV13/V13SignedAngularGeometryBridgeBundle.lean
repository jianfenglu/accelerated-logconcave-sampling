import ColdStartV13.V13SignedAngularQuantitativeTerminalBundle
import ColdStartV13.V13SignedAngularQualifierBundle
import ColdStartV13.V13SignedAngularDivGradeBundle
import ColdStartV13.V13SignedAngularExactTape
import ColdStartV13.V13SignedAngularTreePrice
import ColdStartV13.V13SignedAngularGeometryCoreBundle
import ColdStartV13.V13SignedAngularInverseSpatialBank
import ColdStartV13.V13SignedAngularProductBundle
import ColdStartV13.V13SignedAngularAxisPrefixBundle
import ColdStartV13.V13SignedAngularShapePrefixBundle
import Mathlib.Tactic.NoncommRing
import ColdStartV13.V13SignedAngularGeometrySecondBundle
import ColdStartV13.VisitGaussianFixedBudget
import ColdStartV13.VisitGaussianPhysicalB
import ColdStartV13.V13SignedAngularOriginalInverseBank
import ColdStartV13.V13SignedAngularPairBochner
import ColdStartV13.V13SignedAngularCenterColumn
import ColdStartV13.V13SignedAngularAffineInverse
import ColdStartV13.V13SignedAngularPackedInverse
import ColdStartV13.V13SignedAngularDivergenceProduct
import ColdStartV13.V13SignedAngularFlattenMaterial
import ColdStartV13.V13SignedAngularSkewNorm
import ColdStartV13.V13SignedAngularTangentBank
import ColdStartV13.V13SignedAngularScheduleScale
import Mathlib.Analysis.Normed.Operator.Basic
import ColdStartV13.V13SignedAngularActualBC
import ColdStartV13.V13SignedAngularNoiseBlock
import ColdStartV13.V13SignedAngularCenterFactor

section
-- Module fragment flat_noise
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.SignedAngularPairBochner ColdStartV13.SignedAngularProductDiv
namespace ColdStartV13.SignedAngularFlatNoise
noncomputable section
variable {I J B:Type} [Fintype I] [Fintype J] [Fintype B]
local notation "X"=>V I
local notation "Y"=>V J

def relabel (e:I≃J):X≃ₗᵢ[ℝ]Y:=LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e

theorem coord (e:I≃J) (z:X) (j:J):relabel e z j=z (e.symm j):=rfl

theorem relabel_preserves (e:I≃J):MeasurePreserving (relabel e) (gaussian I) (gaussian J):=by
  rw [gaussian_eq_stdGaussian,gaussian_eq_stdGaussian]
  exact ⟨(relabel e).continuous.measurable,stdGaussian_map (relabel e)⟩

variable [DecidableEq I] [DecidableEq J]

theorem relabel_basis (e:I≃J) (i:I):relabel e (basisDir i)=basisDir (e i):=by
  apply PiLp.ext
  intro j
  rw [coord]
  simp [basisDir,EuclideanSpace.single,Equiv.symm_apply_eq]

theorem relabel_partial (e:I≃J) (f:Y→ℝ) (hf:Differentiable ℝ f) (i:I) (z:X):
    partialD i (f ∘ relabel e) z=partialD (e i) f (relabel e z):=by
  have H:=((hf (relabel e z)).hasFDerivAt).comp z (relabel e).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  unfold partialD
  rw [H.fderiv,ContinuousLinearMap.comp_apply]
  change (fderiv ℝ f (relabel e z)) (relabel e (basisDir i))=_
  rw [relabel_basis]

/-- The divergence in the Appendix's sum-index convention and in the
Gaussian Sobolev angle tape's Bool-product convention are literally
the same, after just a measure-preserving coordinate permutation. -/
theorem relabel_div (e:I≃J) (F:J→Y→ℝ) (hF:∀j,Differentiable ℝ (F j)) (z:X):
    divergence (fun i=>F (e i) ∘ relabel e) z=
      divergence F (relabel e z):=by
  unfold divergence adjoint
  apply Fintype.sum_equiv e
  intro i
  rw [relabel_partial e (F (e i)) (hF (e i)),coord,e.symm_apply_apply]
  rfl

omit [DecidableEq I] [DecidableEq J] in
theorem relabel_mean_square (e:I≃J) (Q:Y→V B) (hQ:MemLp Q 2 (gaussian J))
    {C:ℝ} (H:(∫z,‖Q z‖^2 ∂gaussian J)≤C):
    MemLp (Q ∘ relabel e) 2 (gaussian I) ∧
      (∫z,‖Q (relabel e z)‖^2 ∂gaussian I)≤C:=by
  let L:MeasurableEquiv X Y:=(relabel e).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  refine ⟨hQ.comp_measurePreserving (relabel_preserves e),?_⟩
  rw [(relabel_preserves e).integral_comp L.measurableEmbedding (fun z:Y=>‖Q z‖^2)]
  exact H

theorem original_two_seed_law {ι:Type} [Fintype ι]:
    MeasurePreserving
      (fun z:V (Bool×ι)=>split ι (relabel (Equiv.boolProdEquivSum ι) z))
      (gaussian (Bool×ι)) (γ₂ ι):=
  (split_law (ι:=ι)).comp (relabel_preserves _)

end
end ColdStartV13.SignedAngularFlatNoise
#print axioms ColdStartV13.SignedAngularFlatNoise.relabel_div
#print axioms ColdStartV13.SignedAngularFlatNoise.relabel_mean_square
#print axioms ColdStartV13.SignedAngularFlatNoise.original_two_seed_law

end

section
-- Module fragment noise_inverse
open Set Finset
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitGaussianFixedCenter
open ColdStartV13.SignedAngularActiveCommutator ColdStartV13.SignedAngularCenterColumn
namespace ColdStartV13.SignedAngularNoiseInverse
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
local notation "X"=>V (Option Bool×ι)

omit [DecidableEq ι] in
theorem active_coordinate (z:W) (k:Bool×ι):twoBlocks z (twoCoordinates k)=z k:=by
  simpa only [pull,map_zero,zero_add] using pull_coord (0:E) z k

omit [DecidableEq ι] in
theorem zero_center (z:W) (i:ι):twoBlocks z (none,i)=0:=by
  simp [twoBlocks,includeBlock_apply]

omit [DecidableEq ι] in
/-- The actual padding by the original external center is orthogonal.
Its adjoint therefore removes the center without any extra Gaussian
coordinate, normalization, or loss. -/
theorem active_adjoint : (twoBlocks:W→L[ℝ]X).adjoint.comp twoBlocks=ContinuousLinearMap.id ℝ W:=by
  apply ((twoBlocks:W→L[ℝ]X).norm_map_iff_adjoint_comp_self).mp
  intro z
  have H:‖(twoBlocks:W→L[ℝ]X) z‖^2=‖z‖^2:=by
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,Fintype.sum_prod_type,
      Fintype.sum_option]
    have h(b:Bool)(i:ι):twoBlocks z (some b,i)=z (b,i):=active_coordinate z (b,i)
    simp [zero_center,h]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp H

end
end ColdStartV13.SignedAngularNoiseInverse
#print axioms ColdStartV13.SignedAngularNoiseInverse.active_adjoint

end

section
-- Module fragment packed_bridge
open Set Finset
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.SignedAngularCenterColumn ColdStartV13.SignedAngularVelocityGaussian
open ColdStartV13.SignedAngularPairBochner ColdStartV13.SignedAngularProductDiv ColdStartV13.SignedAngularFlattenMaterial
open ColdStartV13.SignedAngularFlatNoise ColdStartV13.SignedAngularNoiseInverse
open ColdStartV13.SignedAngularPackedInverse ColdStartV13.SignedAngularPackedObservation
open ColdStartV13.VisitGaussianFixedCenter
open ColdStartV13.SignedAngularSkewReinsert (one_vector)
open ColdStartV13.ImplicitRowVolterra
namespace ColdStartV13.SignedAngularPackedBridge
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "P"=>E×(E×E)
local notation "X"=>V (Option Bool×ι)
local notation "D"=>V (ι⊕ι)
local notation "W"=>V (Bool×ι)

def originalNoisePad : D→L[ℝ]X:=
  (packL: P→L[ℝ]X).comp ((ContinuousLinearMap.inr ℝ E (E×E)).comp (unflatten ι))

def toBool : D≃ₗᵢ[ℝ]W:=relabel (Equiv.boolProdEquivSum ι).symm

omit [DecidableEq ι] in
theorem original_pad_eq :
    (originalNoisePad:D→L[ℝ]X)=(twoBlocks:W→L[ℝ]X).comp (toBool:D≃ₗᵢ[ℝ]W).toContinuousLinearEquiv.toContinuousLinearMap:=by
  apply ContinuousLinearMap.ext
  intro p
  apply PiLp.ext
  rintro ⟨b,i⟩
  cases b with
  | none=>
    change (packL ((0:E),(split ι p))) (none,i)=twoBlocks (toBool p) (none,i)
    rw [zero_center]
    rfl
  | some b=>
    change (packL ((0:E),(split ι p))) (some b,i)=twoBlocks (toBool p) (twoCoordinates (b,i))
    rw [active_coordinate]
    cases b <;> rfl

omit [DecidableEq ι] in
theorem original_pad_adjoint:
    (originalNoisePad:D→L[ℝ]X).adjoint.comp originalNoisePad=ContinuousLinearMap.id ℝ D:=by
  apply (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (originalNoisePad:D→L[ℝ]X)).mp
  intro p
  rw [original_pad_eq]
  change ‖(twoBlocks:W→L[ℝ]X) ((toBool:D≃ₗᵢ[ℝ]W) p)‖=‖p‖
  have hN:=((twoBlocks:W→L[ℝ]X).norm_map_iff_adjoint_comp_self).mpr (active_adjoint (ι:=ι))
  rw [hN,(toBool:D≃ₗᵢ[ℝ]W).norm_map]

omit [DecidableEq ι] in
theorem packing_center :
    (packL: P→L[ℝ]X).comp (ContinuousLinearMap.inl ℝ E (E×E))=
      includeBlock (none:Option Bool):=by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  rintro ⟨b,i⟩
  cases b with
  | none=>rfl
  | some b=>cases b <;> rfl

omit [DecidableEq ι] in
theorem packed_derivative_eq (r t θ:ℝ) (Q:X→C(UnitInterval,E)) (u:UnitInterval) (p:P)
    (hQ:ContDiffAt ℝ 1 (Q ∘ packL) p):
    fderiv ℝ (fun x=>packL (lifted r t θ (Q ∘ packL) u (unpackL x))) (packL p)=
      (packL:P→L[ℝ]X).comp ((fderiv ℝ (lifted r t θ (Q ∘ packL) u) p).comp unpackL):=by
  let f:P→P:=lifted r t θ (Q ∘ packL) u
  have hF:ContDiffAt ℝ 1 f p:=contDiffAt_fst.prodMk (observe_smooth hQ u)
  have h:= (hF.differentiableAt one_ne_zero).hasFDerivAt
  have h₁:HasFDerivAt f (fderiv ℝ f p) (unpackL ((packL:P→L[ℝ]X) p)):=by
    rw [unpack_pack]
    exact h
  have h':=h₁.comp ((packL:P→L[ℝ]X) p) (unpackL:X→L[ℝ]P).hasFDerivAt
  exact ((packL:P→L[ℝ]X).hasFDerivAt.comp ((packL:P→L[ℝ]X) p) h').fderiv

omit [DecidableEq ι] in
theorem packed_force_eq (F:X→E) (p:P) (hF:DifferentiableAt ℝ F (packL p)):
    (fderiv ℝ F (packL p)).comp packL=fderiv ℝ (F ∘ packL) p:=
  ((hF.hasFDerivAt).comp p (packL:P→L[ℝ]X).hasFDerivAt).fderiv.symm

omit [DecidableEq ι] in
theorem packed_center_column (A:P→L[ℝ]P) (B:X→L[ℝ]E) (H:E→L[ℝ]E)
    (r:ℝ) (hA:A.IsInvertible)
    (hB:(B.comp packL).comp (A.inverse.comp (ContinuousLinearMap.inl ℝ E (E×E)))=r • H):
    B.comp ((((packL:P→L[ℝ]X).comp (A.comp unpackL)).inverse).comp (includeBlock (none:Option Bool)))=r • H:=by
  rw [(conj_inverse_aux hA).2,←packing_center]
  apply ContinuousLinearMap.ext
  intro e
  have hh:=congrArg (fun L:E→L[ℝ]E=>L e) hB
  change B (packL (A.inverse (unpackL (packL (e,0)))))=r • H e
  rw [unpack_pack]
  exact hh

end
end ColdStartV13.SignedAngularPackedBridge
#print axioms ColdStartV13.SignedAngularPackedBridge.original_pad_adjoint

#print axioms ColdStartV13.SignedAngularPackedBridge.packed_center_column

end

section
-- Module fragment adjoint_padding
open Set
open scoped InnerProduct
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.SignedAngularAtomTape ColdStartV13.SignedAngularGainAtoms
namespace ColdStartV13.SignedAngularAdjointPadding
noncomputable section
variable {ι B:Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B]
local notation "E"=>V ι
local notation "V₀"=>V (B×ι)

theorem include_basis (b:B) (i:ι):
    includeBlock b (basisDir i)=basisDir (b,i):=by
  apply PiLp.ext
  rintro ⟨j,k⟩
  by_cases h:j=b <;> simp [h,basisDir,EuclideanSpace.single,includeBlock_apply,Prod.mk.injEq]

/-- The original block readout is exactly the Hilbert adjoint of its
canonical coordinate padding, not just a norm-bounded left inverse. -/
theorem include_adjoint (b:B):
    (includeBlock (ι:=ι) b).adjoint=projectBlock b:=by
  apply ContinuousLinearMap.ext
  intro q
  apply PiLp.ext
  intro k
  have H:=ContinuousLinearMap.adjoint_inner_right (includeBlock b) (basisDir k) q
  rw [include_basis] at H
  simpa only [basisDir,EuclideanSpace.inner_single_left,map_one,one_mul,projectBlock_apply] using H

theorem project_adjoint (b:B):
    (projectBlock (ι:=ι) b).adjoint=includeBlock b:=by
  rw [←include_adjoint,ContinuousLinearMap.adjoint_adjoint]

theorem projected_center_adj {W:Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (N:W→L[ℝ]V₀) (h:E→L[ℝ]W) (b:B):
    ((includeBlock b).comp (projectBlock b)).comp
      (((N.comp h).comp (projectBlock b)).adjoint)=
      (includeBlock b).comp (h.adjoint.comp N.adjoint):=by
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,project_adjoint]
  have hId:(projectBlock (ι:=ι) b).comp (includeBlock b)=ContinuousLinearMap.id ℝ E:=by
    apply ContinuousLinearMap.ext
    exact project_includeBlock b
  simp only [ContinuousLinearMap.comp_assoc]
  conv_lhs => rw [←ContinuousLinearMap.comp_assoc (projectBlock (ι:=ι) b) (includeBlock b),hId,ContinuousLinearMap.id_comp]

end
end ColdStartV13.SignedAngularAdjointPadding
#print axioms ColdStartV13.SignedAngularAdjointPadding.include_adjoint
#print axioms ColdStartV13.SignedAngularAdjointPadding.projected_center_adj

end

section
-- Module fragment gain_geometry_read
open Set
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.SignedAngularAtomTape ColdStartV13.SignedAngularGainAtoms
open ColdStartV13.SignedAngularPackedBridge ColdStartV13.SignedAngularPackedObservation
open ColdStartV13.SignedAngularCenterColumn ColdStartV13.SignedAngularFlattenMaterial
open ColdStartV13.SignedAngularTangentBank ColdStartV13.SignedAngularScheduleScale
open ColdStartV13.SignedAngularLegView ColdStartV13.SignedAngularChart ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.GainPath ColdStartV13.SignedAngularVelocityGaussian
namespace ColdStartV13.SignedAngularGainGeometryRead
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "D"=>V (ι⊕ι)
local notation "X"=>V (Option Bool×ι)
local notation "Op"=>X→L[ℝ]X
local notation "Path"=>C(UnitInterval,Op)
local notation "Tape"=>Path×Path

omit [DecidableEq ι] in
theorem gain_pad_as_original (h:Gain):
    (paddedGain h.1 h.2:Op)=
      originalNoisePad.comp (((flatten ι).comp (gainBank h)).comp (projectBlock none)):=by
  apply ContinuousLinearMap.ext
  intro p
  let q:=projectBlock (none:Option Bool) p
  have hp:unflatten ι (flatten ι (gainBank h q))=gainBank h q:=(SignedAngularPairBochner.split ι).apply_symm_apply _
  change h.1 • includeBlock (some false) q+h.2 • includeBlock (some true) q=
    packL (0,unflatten ι (flatten ι (gainBank h q)))
  rw [hp,gainBank_apply]
  apply PiLp.ext
  rintro ⟨j,i⟩
  cases j with
  | none=>simp [includeBlock_apply,packL,packed]
  | some b=>cases b <;> simp [includeBlock_apply,packL,packed,PiLp.smul_apply,smul_eq_mul]

def normalizedTangentPath (ψ ρ:ℝ):Path :=
  ⟨fun u=>((-ψ*vertRamp u)/ρ^2) • gainV,
    (((continuous_const.mul ((continuous_const.mul continuous_subtype_val).min continuous_const)).div_const _).smul continuous_const)⟩

def normalizedTangentTape (ψ ρ:ℝ):Tape:=onLegs (normalizedTangentPath ψ ρ)

omit [DecidableEq ι] in
theorem tangent_path_value (ψ ρ:ℝ) (u:UnitInterval):
    (normalizedTangentPath (ι:=ι) ψ ρ) u=scaledTangent ψ ρ u:=by
  simp [normalizedTangentPath,scaledTangent,tangent,gainV,paddedGain,
    ContinuousLinearMap.smul_comp,smul_smul]

omit [DecidableEq ι] in
theorem unscaled_tangent (ψ ρ:ℝ) (hρ:ρ≠0) (u:UnitInterval):
    ρ^2 • (normalizedTangentPath (ι:=ι) ψ ρ) u=
      originalNoisePad.comp (((flatten ι).comp (gainBank (tangent ψ u))).comp (projectBlock none)):=by
  rw [←gain_pad_as_original (tangent ψ u),tangent_path_value]
  change ρ^2 • (paddedGain 0 (((tangent ψ u).2)/ρ^2):Op)=paddedGain 0 (tangent ψ u).2
  have hs (s : ℝ) : (paddedGain 0 s:Op)=s • (gainV:Op) :=
    (gain_scale (ι:=ι) 0 s).trans (by
      apply ContinuousLinearMap.ext
      intro w
      apply PiLp.ext
      intro i
      change (0:ℝ)*((gainH:Op) w) i+s*((gainV:Op) w) i=s*((gainV:Op) w) i
      rw [zero_mul,zero_add])
  have hc : ρ^2*((tangent ψ u).2/ρ^2)=(tangent ψ u).2 := by
    rw [mul_comm,div_mul_cancel₀ _ (pow_ne_zero _ hρ)]
  calc
    _ = ρ^2 • (((tangent ψ u).2/ρ^2) • (gainV:Op)) :=
      congrArg (fun x : Op=>ρ^2 • x) (hs _)
    _ = (tangent ψ u).2 • (gainV:Op) := by rw [smul_smul,hc]
    _ = _ := (hs _).symm

end
end ColdStartV13.SignedAngularGainGeometryRead
#print axioms ColdStartV13.SignedAngularGainGeometryRead.gain_pad_as_original
#print axioms ColdStartV13.SignedAngularGainGeometryRead.unscaled_tangent

end

section
-- Module fragment spliced_prefix
open Set MeasureTheory
open ColdStartV13.ImplicitRowVolterra ColdStartV13.SignedAngularTwoLeg ColdStartV13.SignedAngularLegView
namespace ColdStartV13.SignedAngularSplicedPrefix
noncomputable section
variable {R:Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]
local notation "Path"=>C(UnitInterval,R)
local notation "P"=>Path×Path

def spliceLegs (F G:Path):P:=((onLegs F).1,(onLegs G).2)

omit [CompleteSpace R] in
/-- Exact physical times of the split tape's two Bochner integrals.
Separate continuous integrands on the two legs allow different
one-sided gain slopes at the common junction. -/
theorem prefix_intervals (r:ℝ) (F G:Path) (u:UnitInterval):
    (prefixTape r (spliceLegs F G)).1 u=
      r • (∫s in (0:ℝ)..((u:ℝ)/2),ImplicitRowVolterra.extend F s) ∧
    (prefixTape r (spliceLegs F G)).2 u=
      r • ((∫s in (0:ℝ)..(1/2),ImplicitRowVolterra.extend F s)+
        (∫s in (1/2:ℝ)..(1/2+(u:ℝ)/2),ImplicitRowVolterra.extend G s)):=by
  have h(t:UnitInterval)(V:Path):
      (∫s in Icc (0:ℝ) (t:ℝ),ImplicitRowVolterra.extend V s)=(∫s in (0:ℝ)..(t:ℝ),ImplicitRowVolterra.extend V s):=by
    rw [intervalIntegral.integral_of_le t.2.1,integral_Icc_eq_integral_Ioc]
  have hr(V:R):(r/2) • V=r • ((1/2:ℝ) • V):=by rw [smul_smul]; congr 1; ring
  constructor
  · have H₁:=(congrArg Prod.fst (prefixTape_formula r (spliceLegs F G) u))
    change (prefixTape r (spliceLegs F G)).1 u=
      (r/2) • (∫s in Icc (0:ℝ) (u:ℝ),ImplicitRowVolterra.extend ((onLegs F).1) s) at H₁
    rw [H₁,h,hr]
    exact congrArg (fun v:R=>r • v) (integral_first F u)
  · have H₂:=(congrArg Prod.snd (prefixTape_formula r (spliceLegs F G) u))
    change (prefixTape r (spliceLegs F G)).2 u=
      (r/2) • ((∫s in Icc (0:ℝ) 1,ImplicitRowVolterra.extend ((onLegs F).1) s)+
        (∫s in Icc (0:ℝ) (u:ℝ),ImplicitRowVolterra.extend ((onLegs G).2) s)) at H₂
    have Hfull:=h fullEnd ((onLegs F).1)
    change (∫s in Icc (0:ℝ) 1,ImplicitRowVolterra.extend ((onLegs F).1) s)=
      (∫s in (0:ℝ)..1,ImplicitRowVolterra.extend ((onLegs F).1) s) at Hfull
    rw [H₂,Hfull,h u,hr,smul_add]
    have h₀:=integral_first F fullEnd
    change (1/2:ℝ) • (∫s in (0:ℝ)..1,ImplicitRowVolterra.extend ((onLegs F).1) s)=
      (∫s in (0:ℝ)..(1/2),ImplicitRowVolterra.extend F s) at h₀
    have h₁:=integral_second G u
    change r • (((1/2:ℝ) • (∫s in (0:ℝ)..1,ImplicitRowVolterra.extend ((onLegs F).1) s))+
        ((1/2:ℝ) • (∫s in (0:ℝ)..(u:ℝ),ImplicitRowVolterra.extend ((onLegs G).2) s)))=_
    rw [h₀,h₁]

end
end ColdStartV13.SignedAngularSplicedPrefix
#print axioms ColdStartV13.SignedAngularSplicedPrefix.prefix_intervals

end

section
-- Module fragment force_coordinate
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.SignedAngularFlatNoise ColdStartV13.SignedAngularSkewRule
open private ColdStartV13.GaussianSobolevGrowth.partial_const_mul from ColdStartV13.GaussianSobolevGrowth
namespace ColdStartV13.SignedAngularForceCoordinate
noncomputable section
variable {I J F:Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype F] [DecidableEq F]

theorem div_scale (c:ℝ) (U:I→V I→ℝ) (p:V I) (hU:∀i,DifferentiableAt ℝ (U i) p):
    divergence (fun i w=>c*U i w) p=c*divergence U p:=by
  unfold divergence adjoint
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [ColdStartV13.GaussianSobolevGrowth.partial_const_mul i p (hU i)]
  ring

omit [DecidableEq F] in
/-- Transfer of the exact first signed force row between the original
sum-type flattening in the canonical local calculation and the
Bool-product flattening used in the terminal Sobolev estimate. -/
theorem vector_force_read (e:J≃I) (p:V J) (c:ℝ)
    (U:I→V I→V F) (vF:F→J→V J→ℝ)
    (hU:∀i,Differentiable ℝ (U i)) (hV:∀j i,Differentiable ℝ (vF j i))
    (H:∀i j w,U (e i) (relabel e w) j=c*vF j i w) (j:F):
    vectorDiv univ U (relabel e p) j=c*noiseDiv univ (vF j) p:=by
  rw [vectorDiv_coord univ _ _ (fun i _=>hU i (relabel e p))]
  change divergence (fun i w=>U i w j) (relabel e p)=c*divergence (vF j) p
  let L:V F→L[ℝ]ℝ:=EuclideanSpace.proj j
  have hR(i:I):Differentiable ℝ (fun w=>U i w j):=L.differentiable.comp (hU i)
  rw [←relabel_div e _ hR]
  have hE:(fun i:J=>(fun w:V I=>U (e i) w j) ∘ relabel e)=(fun i w=>c*vF j i w):=
    funext (fun i=>funext (fun w=>H i j w))
  rw [hE,div_scale c (vF j) p (fun i=>hV j i p)]

end
end ColdStartV13.SignedAngularForceCoordinate
#print axioms ColdStartV13.SignedAngularForceCoordinate.vector_force_read

end

section
-- Module fragment coefficient_join
open Set MeasureTheory
open ColdStartV13.ImplicitRowVolterra
open ColdStartV13.SignedAngularAugmentedCoefficient
open ColdStartV13.SignedAngularSplicedPrefix
open ColdStartV13.SignedAngularTwoLeg ColdStartV13.SignedAngularLegView
namespace ColdStartV13.SignedAngularCoefficientJoin
noncomputable section
variable {E W X:Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
local notation "O"=>X→L[ℝ]X
local notation "V"=>W→L[ℝ]W
local notation "Path"=>C(UnitInterval,O)

/-- Raw coefficient calculation on a fixed original center and pair of
Gaussian seeds. The integrals are precisely the first and second
original oriented prefixes, including the common junction. -/
theorem prefix_columns (r:ℝ) (N:W→L[ℝ]X) (e:E→L[ℝ]X)
    (J:W→L[ℝ]W) (A:O) (B:X→L[ℝ]E) (h:E→L[ℝ]W)
    (S₀ S₁:Path) (K₀ K₁:ℝ→V)
    (hA:A.comp N=N.comp J) (hN:N.adjoint.comp N=ContinuousLinearMap.id ℝ W)
    (hf:∀b∈Icc (0:ℝ) (1/2), (ImplicitRowVolterra.extend S₀ b).comp N=r • N.comp (K₀ b))
    (hg:∀b∈Icc (1/2:ℝ) 1, (ImplicitRowVolterra.extend S₁ b).comp N=r • N.comp (K₁ b))
    (hK₀:IntervalIntegrable K₀ volume 0 (1/2))
    (hK₁:IntervalIntegrable K₁ volume (1/2) 1)
    (p:Bool) (u:UnitInterval) :
    let b:=if p then (1/2:ℝ)+(u:ℝ)/2 else (u:ℝ)/2
    let I:=if p then (prefixTape r (spliceLegs S₀ S₁)).2 u else
      (prefixTape r (spliceLegs S₀ S₁)).1 u
    (B.comp (((A.comp e).comp ((N.comp h).adjoint.comp A.adjoint))+I)).comp N=
      B.comp (((A.comp e).comp (h.adjoint.comp J.adjoint))+
        r^2 • N.comp ((∫s in (0:ℝ)..min b (1/2),K₀ s)+
          ∫s in min b (1/2)..b,K₁ s)):=by
  intro b I
  let P:O→L[ℝ](W→L[ℝ]X):=(ContinuousLinearMap.compL ℝ W X X).flip N
  let Q:V→L[ℝ](W→L[ℝ]X):=ContinuousLinearMap.compL ℝ W W X N
  have hIntegral (S:Path) (K:ℝ→V) (l v:ℝ)
      (hlv:l≤v) (hK:IntervalIntegrable K volume l v)
      (hc:∀s∈Icc l v,(ImplicitRowVolterra.extend S s).comp N=r • N.comp (K s)):
      (∫s in l..v,ImplicitRowVolterra.extend S s).comp N=r • N.comp (∫s in l..v,K s):=by
    change P (∫s in l..v,ImplicitRowVolterra.extend S s)=r • Q (∫s in l..v,K s)
    rw [←P.intervalIntegral_comp_comm ((ImplicitRowVolterra.extend S).continuous.intervalIntegrable l v),
      ←Q.intervalIntegral_comp_comm hK,←intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hlv]
    exact hc
  have hu₀:0≤(u:ℝ)/2:=by linarith only [u.2.1]
  have hu₁:(u:ℝ)/2≤1/2:=by linarith only [u.2.2]
  have hu₂:(1/2:ℝ)+(u:ℝ)/2≤1:=by linarith only [u.2.2]
  have hpref:=prefix_intervals r S₀ S₁ u
  have hcenter:=center_read N e J A h hA hN
  have h0(v:ℝ)(hv₀:0≤v)(hv₁:v≤1/2):
      (∫s in (0:ℝ)..v,ImplicitRowVolterra.extend S₀ s).comp N=r • N.comp (∫s in (0:ℝ)..v,K₀ s):=
    hIntegral S₀ K₀ 0 v hv₀
      (hK₀.mono_set (by rw [uIcc_of_le hv₀,uIcc_of_le (by norm_num : (0:ℝ)≤1/2)];exact Icc_subset_Icc le_rfl hv₁))
      (fun s hs=>hf s ⟨hs.1,hs.2.trans hv₁⟩)
  have h1(v:ℝ)(hv₀:1/2≤v)(hv₁:v≤1):
      (∫s in (1/2:ℝ)..v,ImplicitRowVolterra.extend S₁ s).comp N=r • N.comp (∫s in (1/2:ℝ)..v,K₁ s):=
    hIntegral S₁ K₁ _ v hv₀
      (hK₁.mono_set (by rw [uIcc_of_le hv₀,uIcc_of_le (by norm_num : (1/2:ℝ)≤1)];exact Icc_subset_Icc le_rfl hv₁))
      (fun s hs=>hg s ⟨hs.1,hs.2.trans hv₁⟩)
  rw [ContinuousLinearMap.comp_assoc,ContinuousLinearMap.add_comp,hcenter]
  cases p
  · simp only [b,I,Bool.false_eq_true,ite_false]
    rw [min_eq_left hu₁,hpref.1,ContinuousLinearMap.smul_comp,h0 _ hu₀ hu₁,
      intervalIntegral.integral_same,add_zero,smul_smul,←pow_two]
  · simp only [b,I,ite_eq_left rfl]
    have hv:(1/2:ℝ)≤1/2+(u:ℝ)/2:=by linarith only [hu₀]
    rw [min_eq_right hv,hpref.2,ContinuousLinearMap.smul_comp,ContinuousLinearMap.add_comp,
      h0 _ (by norm_num) le_rfl,h1 _ hv hu₂,←smul_add,smul_smul,←pow_two]
    simp only [ContinuousLinearMap.comp_add]

end
end ColdStartV13.SignedAngularCoefficientJoin
#print axioms ColdStartV13.SignedAngularCoefficientJoin.prefix_columns
end

section
-- Module fragment padded_words
open InnerProductSpace
open ColdStartV13.SignedAngularAugmentedCoefficient
namespace ColdStartV13.SignedAngularPaddedWords
noncomputable section
variable {E W X:Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
local notation "O"=>X→L[ℝ]X

omit [CompleteSpace W] in
theorem center_word (N:W→L[ℝ]X) (e:E→L[ℝ]X) (A:O)
    (h:E→L[ℝ]W) (he:e.adjoint.comp e=ContinuousLinearMap.id ℝ E):
    A*(e.comp e.adjoint)*((N.comp h).comp e.adjoint).adjoint*A.adjoint=
      (A.comp e).comp ((N.comp h).adjoint.comp A.adjoint):=by
  have H(x:E):e.adjoint (e x)=x:=congrArg (fun F:E→L[ℝ]E=>F x) he
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]
  change A (e (e.adjoint (e ((N.comp h).adjoint (A.adjoint x)))))=
    A (e ((N.comp h).adjoint (A.adjoint x)))
  rw [H]

omit [CompleteSpace W] in
theorem skew_word (N:W→L[ℝ]X) (e:E→L[ℝ]X) (A:O) (B:X→L[ℝ]E)
    (h d:E→L[ℝ]W) (he:e.adjoint.comp e=ContinuousLinearMap.id ℝ E):
    A*(((N.comp h).comp e.adjoint)*((e.comp B)*A*(e.comp e.adjoint))*
      ((N.comp d).comp e.adjoint).adjoint)*A.adjoint=
    (A.comp (N.comp h)).comp ((B.comp (A.comp e)).comp (A.comp (N.comp d)).adjoint):=by
  have H(x:E):e.adjoint (e x)=x:=congrArg (fun F:E→L[ℝ]E=>F x) he
  apply ContinuousLinearMap.ext
  intro x
  have hd:((N.comp d).comp e.adjoint).adjoint=e.comp (N.comp d).adjoint:=by
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]
  have ha:(A.comp (N.comp d)).adjoint=(N.comp d).adjoint.comp A.adjoint:=
    ContinuousLinearMap.adjoint_comp _ _
  rw [hd,ha]
  change A (N (h (e.adjoint (e (B (A (e (e.adjoint (e ((N.comp d).adjoint (A.adjoint x)))))))))))=
    A (N (h (B (A (e ((N.comp d).adjoint (A.adjoint x)))))))
  simp only [H]

omit [CompleteSpace W] in
theorem skew_difference (N:W→L[ℝ]X) (e:E→L[ℝ]X) (A:O) (B:X→L[ℝ]E)
    (h d:E→L[ℝ]W) (he:e.adjoint.comp e=ContinuousLinearMap.id ℝ E):
    let m:=e.comp e.adjoint
    let p:=(N.comp h).comp e.adjoint
    let q:=(N.comp d).comp e.adjoint
    A*(p*((e.comp B)*A*m)*q.adjoint-q*((e.comp B)*A*m)*p.adjoint)*A.adjoint=
    ((A.comp (N.comp h)).comp ((B.comp (A.comp e)).comp (A.comp (N.comp d)).adjoint))-
      ((A.comp (N.comp d)).comp ((B.comp (A.comp e)).comp (A.comp (N.comp h)).adjoint)):=by
  intro m p q
  rw [mul_sub,sub_mul,skew_word N e A B h d he,skew_word N e A B d h he]


end
end ColdStartV13.SignedAngularPaddedWords
#print axioms ColdStartV13.SignedAngularPaddedWords.center_word
#print axioms ColdStartV13.SignedAngularPaddedWords.skew_difference
end

section
-- Module fragment original_prefix_factors
open Set Finset MeasureTheory
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.SignedAngularFlattenMaterial
open ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularSource
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularPackedInverse ColdStartV13.SignedAngularPackedBridge
open ColdStartV13.SignedAngularPackedObservation ColdStartV13.SignedAngularNoiseBlock
open ColdStartV13.SignedAngularPairBochner ColdStartV13.SignedAngularScheduleScale
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.GainPath ColdStartV13.GainCenterField
open ColdStartV13.SignedAngularCanonicalInverse
namespace ColdStartV13.SignedAngularOriginalPrefixFactors
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "P"=>E×(E×E)
local notation "X"=>V (Option Bool×ι)
local notation "W"=>E×E
local notation "D"=>V (ι⊕ι)
local notation "Path"=>C(UnitInterval,E)

omit [DecidableEq ι] in
set_option maxHeartbeats 600000 in
/-- Literal original solution on a single fixed angle. Relating the
center and active columns to the packed adjoint tape makes no change of
the selected solution, center, or stochastic input. -/
theorem prefix_factors {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hd:t^2+θ^2<1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (m:E) (hmode:∀x,U m≤U x)
    (Y Q:X→Path) (hQC:ContDiff ℝ 2 Q)
    (hY:∀p:P,Y (packL p)=affine r t θ (packed p.1 p.2.1 p.2.2)+
      orderedOp r t θ (Q (packL p)))
    (hQ:∀p:P,∀u,Q (packL p) u=posteriorForce (scaledPotential U a) (width r t θ u) (Y (packL p) u))
    (x:E) (p:D) (u:UnitInterval) :
    let q:P:=(x,split ι p)
    let g:Gain:=(orderedGain t θ false u,orderedGain t θ true u)
    let obs:=observe r t θ (Q ∘ packL) u
    let J:=(flatten ι).comp ((fderiv ℝ (fun w:W=>obs (x,w)) q.2).inverse.comp (unflatten ι))
    let H:=fderiv ℝ (posteriorForce (scaledPotential U a) (r*radius g)) (liftedCenter r g (r • x,obs q))
    let A:=fderiv ℝ (fun v:X=>packL (lifted r t θ (Q ∘ packL) u (unpackL v))) (packL q)
    let B:=fderiv ℝ (fun v:X=>Q v u) (packL q)
    A.IsInvertible ∧
      A.inverse.comp (originalNoisePad:D→L[ℝ]X)=originalNoisePad.comp J ∧
      B.comp (A.inverse.comp (includeBlock (none:Option Bool)))=r • H ∧
      B.comp (packL:P→L[ℝ]X)=fderiv ℝ (fun v:P=>Q (packL v) u) q:=by
  intro q g obs J H A B
  let A₀:=fderiv ℝ (lifted r t θ (Q ∘ packL) u) q
  let D₀:=fderiv ℝ (fun w:W=>obs (x,w)) q.2
  have hCP:ContDiff ℝ 2 (Q ∘ packL):=hQC.comp (packL:P→L[ℝ]X).contDiff
  have hAt:ContDiffAt ℝ (1+1:ℕ) (Q ∘ packL) q:=by simpa using hCP.contDiffAt
  have hAt₁:ContDiffAt ℝ 1 (Q ∘ packL) q:=hCP.contDiffAt.of_le (by norm_num)
  have hChart:=physical_center_column 1 hk ha hr hr1 hU hsc hLip m hmode hd
    (Y ∘ packL) (Q ∘ packL) (fun v=>by simpa using hCP.contDiffAt (x:=v)) hY hQ u q
  have hA₀:A₀.IsInvertible:=hChart.1
  have hAp:A=(packL:P→L[ℝ]X).comp (A₀.comp unpackL):=
    packed_derivative_eq r t θ Q u q hAt₁
  have hA:A.IsInvertible:=by
    rw [hAp]
    exact (conj_inverse_aux hA₀).1
  have hB₀:DifferentiableAt ℝ (fun v:X=>Q v u) (packL q):=
    ((ContinuousMap.evalCLM ℝ u):Path→L[ℝ]E).differentiableAt.comp _
      (hQC.differentiable (by norm_num) _)
  have hBpack:B.comp (packL:P→L[ℝ]X)=fderiv ℝ (fun v:P=>Q (packL v) u) q:=
    packed_force_eq _ q hB₀
  have hw:r*radius g=width r t θ u:=by
    unfold radius
    change r*Real.sqrt (1-(g.1^2+g.2^2))=r*Real.sqrt (1-g.1^2-g.2^2)
    rw [sub_add_eq_sub_sub]
  have hc:liftedCenter r g (r • x,obs q)=Y (packL q) u:=by
    have he:=center_of_obs r t θ x (split ι p).1 (split ι p).2 (Y (packL q)) (Q (packL q)) (hY q) u
    rw [he]
    change liftedCenter r g (r • x,obs q)=r • x+r • (g.1 • (obs q).1+g.2 • (obs q).2)
    simp only [liftedCenter,ColdStartV13.GainFieldLipschitz.centerLinear,add_apply,
      ContinuousLinearMap.comp_apply,_root_.smul_apply,smul_add,smul_smul]
    rfl
  have hH:H=fderiv ℝ (posteriorForce (scaledPotential U a) (width r t θ u)) (Y (packL q) u):=by
    dsimp only [H]
    rw [hw,hc]
  refine ⟨hA,?_,?_,hBpack⟩
  · have hb:=ordered_noise_inverse hk ha hr hr1 hU hsc hLip m hmode hd x
      (fun z:W=>Y (packL (x,z))) (fun z:W=>Q (packL (x,z)))
      (fun z=>hY (x,z)) (fun z=>hQ (x,z)) u
    have ho:DifferentiableAt ℝ obs q:=(observe_smooth hAt₁ u).differentiableAt one_ne_zero
    rw [hAp,(conj_inverse_aux hA₀).2]
    apply ContinuousLinearMap.ext
    intro w
    change (packL:P→L[ℝ]X) (A₀.inverse (unpackL (packL (0,unflatten ι w))))=
      packL (0,unflatten ι (flatten ι (D₀.inverse (unflatten ι w))))
    rw [unpack_pack]
    change packL (A₀.inverse (0,unflatten ι w))=packL (0,(split ι) ((split ι).symm (D₀.inverse (unflatten ι w))))
    rw [(split ι).apply_symm_apply]
    exact congrArg (packL:P→L[ℝ]X) (inverse_on_noise obs q (unflatten ι w) ho (hb.2 q.2).2)
  · rw [hAp]
    exact packed_center_column A₀ B H r hA₀ (by rw [hBpack,hH];exact hChart.2.2)
end
end ColdStartV13.SignedAngularOriginalPrefixFactors
#print axioms ColdStartV13.SignedAngularOriginalPrefixFactors.prefix_factors
end

section
-- Module fragment force_bridge
open Set Finset MeasureTheory
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.SignedAngularFlatNoise ColdStartV13.SignedAngularForceCoordinate
open ColdStartV13.SignedAngularPackedBridge ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularPairBochner ColdStartV13.SignedAngularActiveCommutator
open ColdStartV13.VisitGaussianFixedCenter
open ColdStartV13.SignedAngularVelocityGaussian
open ColdStartV13.SignedAngularSkewRule
namespace ColdStartV13.SignedAngularForceBridge
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "N"=>Bool×ι
local notation "W"=>V N
local notation "K"=>Option Bool×ι
local notation "X"=>V K
local notation "D"=>V (ι⊕ι)
local notation "Op"=>X→L[ℝ]X

omit [DecidableEq ι] in
theorem point_packing (x:E) (w:W):
    packL (x,split ι (relabel (Equiv.boolProdEquivSum ι) w))=pull x w:=by
  apply PiLp.ext
  rintro ⟨b,i⟩
  cases b with
  | none=>simp [pull,packL,packed,twoBlocks,includeBlock_apply]
  | some b=>
    cases b
    · simpa [pull,packL,packed,twoBlocks,includeBlock_apply,projectBlock_apply] using
        (coord (Equiv.boolProdEquivSum ι) w (Sum.inl i))
    · simpa [pull,packL,packed,twoBlocks,includeBlock_apply,projectBlock_apply] using
        (coord (Equiv.boolProdEquivSum ι) w (Sum.inr i))

theorem packed_noise_basis (n:N):
    (originalNoisePad:D→L[ℝ]X) (basisDir ((Equiv.boolProdEquivSum ι) n))=
      basisDir (twoCoordinates n):=by
  rw [original_pad_eq]
  change twoBlocks ((toBool:D≃ₗᵢ[ℝ]W) (basisDir ((Equiv.boolProdEquivSum ι) n)))=_
  have he:(toBool:D≃ₗᵢ[ℝ]W) (basisDir ((Equiv.boolProdEquivSum ι) n))=basisDir n:=by
    change relabel (Equiv.boolProdEquivSum ι).symm (basisDir ((Equiv.boolProdEquivSum ι) n))=_
    rw [relabel_basis,Equiv.symm_apply_apply]
  rw [he]
  exact twoBlocks_basis n

/-- Exact force-row identification in the terminal Gaussian field.
It pulls both the divergence and smooth donor back through the same
orthogonal seed-relabeling; nowhere is the center integrated. -/
theorem force_rows (c:ℝ) (x:E) (w:W)
    (U:(ι⊕ι)→D→E) (V:X→Op) (hV:ContDiff ℝ ∞ V)
    (H:∀(i:N)(v:W),U ((Equiv.boolProdEquivSum ι) i) (relabel (Equiv.boolProdEquivSum ι) v)=
      c • projectBlock (none:Option Bool) (V (pull x v) (basisDir (twoCoordinates i))))
    (j:ι):
    vectorDiv univ U (relabel (Equiv.boolProdEquivSum ι) w) j=
      c*noiseDiv univ (fun i v=>V (pull x v) (basisDir (twoCoordinates i)) (none,j)) w:=by
  let e:=Equiv.boolProdEquivSum ι
  let f(i:N)(v:W):E:=projectBlock (none:Option Bool) (V (pull x v) (basisDir (twoCoordinates i)))
  have hL:ContDiff ℝ ∞ (pull x):=contDiff_const.add ((twoBlocks:W→L[ℝ]X).contDiff)
  have hf(i:N):ContDiff ℝ ∞ (f i):=by
    let P:X→L[ℝ]E:=projectBlock (none:Option Bool)
    let Ev:Op→L[ℝ]X:=ContinuousLinearMap.apply ℝ X (basisDir (twoCoordinates i))
    change ContDiff ℝ ∞ (P ∘ Ev ∘ V ∘ pull x)
    exact P.contDiff.comp (Ev.contDiff.comp (hV.comp hL))
  have hup(i:ι⊕ι):U i=(fun v:W=>c • f (e.symm i) v) ∘ relabel e.symm:=by
    funext p
    have hu:=H (e.symm i) (relabel e.symm p)
    have he:relabel e (relabel e.symm p)=p:=by
      apply PiLp.ext
      intro j
      change p (e (e.symm j))=p j
      rw [e.apply_symm_apply]
    rw [e.apply_symm_apply,he] at hu
    exact hu
  have hs(i:ι⊕ι):Differentiable ℝ (U i):=by
    rw [hup]
    exact (((hf _).const_smul c).comp (relabel e.symm).contDiff).differentiable (by simp)
  have hV₀(j:ι)(i:N):Differentiable ℝ (fun v=>V (pull x v) (basisDir (twoCoordinates i)) (none,j)):=by
    let E₀:E→L[ℝ]ℝ:=EuclideanSpace.proj j
    change Differentiable ℝ (E₀ ∘ f i)
    exact (E₀.contDiff.comp (hf i)).differentiable (by simp)
  exact vector_force_read e w c U
    (fun j i v=>V (pull x v) (basisDir (twoCoordinates i)) (none,j)) hs hV₀
    (fun i j v=>congrArg (fun q:E=>q j) (H i v)) j
end
end ColdStartV13.SignedAngularForceBridge
#print axioms ColdStartV13.SignedAngularForceBridge.point_packing
#print axioms ColdStartV13.SignedAngularForceBridge.packed_noise_basis
#print axioms ColdStartV13.SignedAngularForceBridge.force_rows
end
