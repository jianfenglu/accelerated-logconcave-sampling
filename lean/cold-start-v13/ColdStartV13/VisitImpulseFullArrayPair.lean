import ColdStartV13.VisitImpulseSkewPhysicalRead
import ColdStartV13.VisitCoefficientScoreMotion

/-! All derivatives here are on the original full native tape in the
two physical directions of the selected local clock. The ancestor
center is invariant under both insertions, not merely under W refresh. -/
namespace ColdStartV13.VisitImpulseFullArrayPair
open MeasureTheory ProbabilityTheory InnerProductSpace Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientFreshRefresh ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientScoreMotion
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitImpulseSkewPhysicalRead
open ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientArrayCurvature ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitCoefficientBlockExtraction
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.ComparisonTableTree.Frame
noncomputable section
variable {p H d : ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "A" => ArraySpace (Total p H+1) d

def pair (j : Fin (size p H)) (y : A) : Z :=
  (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)

theorem outside (j : Fin (size p H)) (k : Fin (Total p H))
    (ha : k ≠ active j) (hn : k ≠ noise j) (y : A) (v : Z) :
    readBlock k (keep (y+put j v)) = readBlock k (keep y) := by
  simp only [keep_block]
  ext z
  change y (k.castSucc,z)+((port (noise j).castSucc v.1) (k.castSucc,z)+
    (port (active j).castSucc v.2) (k.castSucc,z)) = y (k.castSucc,z)
  rw [port_at,port_at,ite_eq_right (fun he=>hn (Fin.castSucc_injective _ he)),
    ite_eq_right (fun he=>ha (Fin.castSucc_injective _ he)),add_zero,add_zero]

theorem center_const {q L : ℝ} (F : Frame p q L E) (x : E)
    (i : Clock p) (path : List (Clock p)) (j : Fin (size p H))
    (hj : ((physicalWeights p H).get j).1=nodePath i path) (y : A) (v : Z) :
    center F x i path (y+put j v)=center F x i path y := by
  apply actual_center F x _ _ j i path hj
  exact fun k ha hn=>outside j k ha hn y v

theorem insert (j : Fin (size p H)) (y : A) (v : Z) :
    pair j (y+put j v)=pair j y+v := by
  have hN:(noise j).castSucc ≠ (active j).castSucc :=
    fun he=>noise_ne_active j (Fin.castSucc_injective _ he)
  apply Prod.ext
  · ext z
    change y ((noise j).castSucc,z)+((port (noise j).castSucc v.1) ((noise j).castSucc,z)+
      (port (active j).castSucc v.2) ((noise j).castSucc,z)) = y ((noise j).castSucc,z)+v.1 z
    rw [port_at,port_at,ite_eq_left rfl,ite_eq_right hN,add_zero]
  · ext z
    change y ((active j).castSucc,z)+((port (noise j).castSucc v.1) ((active j).castSucc,z)+
      (port (active j).castSucc v.2) ((active j).castSucc,z)) = y ((active j).castSucc,z)+v.2 z
    rw [port_at,port_at,ite_eq_right hN.symm,ite_eq_left rfl,zero_add]

def fibre (j : Fin (size p H)) (y : A) (q : Z) : A :=
  y+put j (q-pair j y)

theorem fibre_self (j : Fin (size p H)) (y : A) : fibre j y (pair j y)=y := by
  simp [fibre]

theorem fibre_pair (j : Fin (size p H)) (y : A) (q : Z) : pair j (fibre j y q)=q := by
  rw [fibre,insert]
  abel

theorem fibre_fderiv {F : A→ℝ} {j : Fin (size p H)} {y : A}
    (hF : DifferentiableAt ℝ F y) (v : Z) :
    fderiv ℝ (F ∘ fibre j y) (pair j y) v=fderiv ℝ F y (put j v) := by
  have h₁:HasFDerivAt (fibre j y) (put j) (pair j y) :=
    (((put j).hasFDerivAt.comp (pair j y) ((hasFDerivAt_id _).sub_const _)).const_add y)
  have h₂:HasFDerivAt F (fderiv ℝ F y) (fibre j y (pair j y)) :=
    (fibre_self j y).symm ▸ hF.hasFDerivAt
  rw [(h₂.comp _ h₁).fderiv,ContinuousLinearMap.comp_apply]


theorem reference (j : Fin (size p H)) (y : A) (v : Z) :
    inner ℝ y (put j v) = inner ℝ (pair j y).1 v.1 + inner ℝ (pair j y).2 v.2 := by
  change inner ℝ y (port (noise j).castSucc v.1+port (active j).castSucc v.2) = _
  rw [inner_add_right,←(port (noise j).castSucc).adjoint_inner_left,
    ←(port (active j).castSucc).adjoint_inner_left,port_adj,port_adj]
  rfl

theorem potential (μ : Measure E) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1)
    (ζ : Reduction p H) (j : Fin (size p H)) (s : ℝ) (y : A) (v : Z) :
    let e := full β (localRetained ζ j s 1)
    let z₀ := z μ β (normalizedRead β e y)
    let g := s*reduced p H ζ j
    fderiv ℝ (arrayV μ β e) y (put j v) =
      inner ℝ (pair j y).1 v.1 + inner ℝ (pair j y).2 v.2 - inner ℝ (g • z₀) v.2 := by
  intro e z₀ g
  rw [score_direction μ hβ e y (put j v),reference,
    show (lift e).adjoint (put j v)=g • v.2 from original_pair_coeff ζ j β s v]
  rw [real_inner_smul_right,real_inner_smul_left]

end
end ColdStartV13.VisitImpulseFullArrayPair
#print axioms ColdStartV13.VisitImpulseFullArrayPair.center_const
#print axioms ColdStartV13.VisitImpulseFullArrayPair.fibre_fderiv
#print axioms ColdStartV13.VisitImpulseFullArrayPair.potential
