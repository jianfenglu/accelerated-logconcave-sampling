import ColdStartV13.V13SignedAngularPathSplitPrice
import ColdStartV13.V13SignedAngularCenterColumn
import ColdStartV13.ImplicitRowKernelBlocks
open Set Filter MeasureTheory Finset
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowKernelBlocks ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.SignedAngularOrderedLift
open ColdStartV13.SignedAngularCenterColumn ColdStartV13.V13OrderedGainGeometry
namespace ColdStartV13.SignedAngularPackedObservation
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "X"=>E×(E×E)
local notation "D"=>V (Option Bool×ι)

def unpackL:D→L[ℝ]X:=
  (projectBlock none).prod ((projectBlock (some false)).prod (projectBlock (some true)))

theorem pack_unpack (x:D):packL (unpackL x)=x:=by
  apply PiLp.ext
  rintro ⟨j,k⟩
  cases j with
  | none=>rfl
  | some b=>cases b <;> rfl

theorem unpack_pack(x:X):unpackL (packL x)=x:=by
  apply Prod.ext
  · apply PiLp.ext
    intro k
    rfl
  · apply Prod.ext <;> apply PiLp.ext <;> intro k <;> rfl

def bothRows (w:E×E):D:=includeBlock (some false) w.1+includeBlock (some true) w.2

theorem pack_noise_difference (x:X) (q:E×E) :
    packL (x.1,(x.2.1-q.1,x.2.2-q.2))=packL x-bothRows q:=by
  have he:(x.1,(x.2.1-q.1,x.2.2-q.2))=x-(0,q):=by
    apply Prod.ext
    · change x.1=x.1-(0:E)
      rw [sub_zero]
    · rfl
  rw [he,map_sub]
  congr 1
  apply PiLp.ext
  rintro ⟨j,k⟩
  cases j with
  | none=>simp [bothRows,packL,packed,includeBlock_apply]
  | some b=>cases b <;> simp [bothRows,packL,packed,includeBlock_apply]

variable {Y Z:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- Signed prefix integration commutes with the literal geometry
pad, not with a dimension-dependent norm comparison. -/
theorem prefix_map (B:ℝ→ℝ) (hB:IntegrableOn B (Set.Icc 0 1) volume)
    (Q:C(UnitInterval,Y)) (L:Y→L[ℝ]Z) (s:UnitInterval):
    prefixCLM B hB (mapPath L Q) s=L (prefixCLM B hB Q s):=by
  rw [prefixCLM_apply,prefixCLM_apply]
  have hB' : IntegrableOn B (Set.Icc (0:ℝ) (s:ℝ)) volume:=hB.mono_set (Set.Icc_subset_Icc_right s.2.2)
  have hI:Integrable (fun u=>B u • extend Q u) (volume.restrict (Set.Icc (0:ℝ) (s:ℝ))):=
    hB'.smul_bdd ‖Q‖ (extend Q).continuous.aestronglyMeasurable (ae_of_all _ (extend_bound Q))
  rw [←L.integral_comp_comm hI]
  simp only [mapPath_extend,map_smul]

/-- The original augmented observation chart is identity minus its
two signed physical prefix integrals, now in the Euclidean blocks
used by the source tensor estimates. -/
theorem packed_observation (r t θ:ℝ) (Q:D→C(UnitInterval,E)) (u:UnitInterval) (p:D):
    packL (lifted r t θ (Q ∘ packL) u (unpackL p))=
      p-r •
        (prefixCLM (slope t θ false) (slope_integrable t θ false)
          (mapPath (includeBlock (some false)) (Q p)) u+
         prefixCLM (slope t θ true) (slope_integrable t θ true)
          (mapPath (includeBlock (some true)) (Q p)) u):=by
  let F:=prefixCLM (slope t θ false) (slope_integrable t θ false) (Q p) u
  let G:=prefixCLM (slope t θ true) (slope_integrable t θ true) (Q p) u
  have hE:lifted r t θ (Q ∘ packL) u (unpackL p)=
    ((unpackL p).1,((unpackL p).2.1-r • F,(unpackL p).2.2-r • G)):=by
    unfold lifted observe obs
    simp only [Function.comp_apply,pack_unpack,F,G]
  rw [hE,pack_noise_difference (unpackL p) (r • F,r • G),pack_unpack,prefix_map,prefix_map]
  change p-(includeBlock (some false) (r • F)+includeBlock (some true) (r • G))=_
  rw [map_smul,map_smul,smul_add]
end
end ColdStartV13.SignedAngularPackedObservation
#print axioms ColdStartV13.SignedAngularPackedObservation.packed_observation

