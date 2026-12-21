import ColdStartV13.V0806PhysicalHeatSplit
import ColdStartV13.VisitStackOriginalTaggedEndpoint
import ColdStartV13.VisitStackOriginalEndpointScore

namespace ColdStartV13.V0806BookThermal
open Set MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.VisitStackNativeFibreChart ColdStartV13.VisitStackThermalProgram
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitActualStackFullWitness (LiteralChronology)
open ColdStartV13.VisitStackOriginalTaggedEndpoint (TaggedEndpoint)
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitTriangularTrace ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitMeanForceLeafDirection (leafCenter)
open ColdStartV13.VisitStackProgramRoutes (unpack)
open ColdStartV13.Quadrature (node)
open ColdStartV13.QuadratureError (node_mem_unitInterval)
open ColdStartV13.VisitStackScheduledReference (local_noise_scale)
open ColdStartV13.GaussianObservationTwo (noiseScale)
open ColdStartV13.VisitStackActualReferenceProduct (Book)
open scoped ContDiff
noncomputable section
variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "B" => X×X
local notation "F₀" => Frame p q L X

/-- The very same ancestral program tagged by the curvature estimate
has its physical heat reference at the true remaining radius. -/
theorem thermal {F : F₀} (hp : 1≤p) {i : Clock p} {l : List (Clock p)}
    {R : Radii l.length} {P : Program X l.length}
    (H : LiteralChronology (depth:=h) F i l R P) : Thermal R P (radius q i l) := by
  induction H with
  | nil f =>
    let t := node ((2^p)^2) i/2
    have hi := node_mem_unitInterval ((2^p)^2) i
    have ht : t∈Icc (0:ℝ) (1/2) := ⟨by dsimp [t]; linarith [hi.1],by dsimp [t]; linarith [hi.2]⟩
    simpa only [radius,rootRadius,List.length_nil,pow_zero,mul_one,t] using Thermal.root t ht f
  | @append l R P j H r hr a b f hR ha hb _ ih =>
    let g := tAt p (q^2) (outIndex j)
    let s := θAt p (q^2) L (outIndex j)
    have hg := out_coords hp j (q^2) L
    have he : a=r*g := ha.trans (congrArg (r*·) hg.1.symm)
    have hs : b=r*s := by rw [hb,show s=0 from hg.2,mul_zero]
    rw [he,hs]
    have hgeo := geometry (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor (outIndex j)
    have hq := F.q_pos
    have hpos : 0<radial g s := lt_of_lt_of_le (by positivity : 0<q^2/2) hgeo.radial_bounds.2.2.1
    have hd : g^2+s^2<1 := by nlinarith [hgeo.radial_bounds.1,sq_pos_of_pos hpos]
    have hth := Thermal.append (hR.symm ▸ ih) hr g s hd f
    have hrad : r*noiseScale g s=radius q i (j::l) := by
      rw [hR,local_noise_scale]
      exact radius_output F.q_pos F.q_ceil hp i j l
    simpa only [←hrad,g,s,hg.1,hg.2,mul_zero] using hth

/-- For an already selected terminal chart, recover its thermal book
on the original fitted map. Only the linear center *after* its last
read is needed for the reference; assigning it the manuscript gains
does not alter a single output coordinate of the chart. -/
theorem book {F : F₀} (hp : 1≤p) (i : Clock p) (l : List (Clock p)) (u : UBox)
    (μ : Measure X) [IsProbabilityMeasure μ] (R' : Radii (l.length+1)) (P' : Program X (l.length+1))
    (hTag : TaggedEndpoint (depth:=h) F i l R' P') (hFib : KnownFibres P')
    (hW : weightsOk (scaled R' P')) (e : Tape X (l.length+1)≃Tape X (l.length+1))
    (he : ∀v,e v=chart P' v) :
    let g := time p (q^2) u.2.1
    let s := tilt (q^2) L u.2.2
    let r := radius q i l
    ∃(R : Radii l.length) (P : Program X l.length) (f : X×B→B) (hr : 0<r),
      let P₁ := Program.block P (r*g) (r*s) f
      R'=R.append r hr ∧ KnownFibres P ∧ LiteralChronology (depth:=h) F i l R P ∧
      (∀a b (z : Input p (h+1) d),leafCenter P z.1.1 (unpack (rawTrace a b i z l))=rawCenter F a b i l z) ∧
      (∀v,e v=chart P₁ v) ∧ weightsOk (scaled (R.append r hr) P₁) ∧
      ∃j,Book μ (R.append r hr) P₁ (r*noiseScale g s) e j := by
  intro g s r
  cases hTag with
  | @append R P hLit r' hr a b f hR hPar =>
    subst r'
    cases hFib with
    | block hf _ _ _ ξ hξ hs₁ hs₂ =>
      let T := Program.block P (r*g) (r*s) f
      have hh := V0806PhysicalHeatSplit.signed F.q_pos F.q_ceil F.L_floor hp i l u.2.1 u.2.2
      have hd : g^2+s^2<1 := hh.1
      have H : Thermal (R.append r hr) T (r*noiseScale g s) := Thermal.append (thermal hp hLit) hr g s hd f
      have hF : KnownFibres T := .block hf _ _ f ξ hξ hs₁ hs₂
      obtain ⟨c,j,hc,_,_,hB,_⟩ := VisitStackNativeReferenceWitness.of_fibres μ (R.append r hr) T H hF
      have hE : e=c := Equiv.ext fun v=>(he v).trans (hc v).symm
      refine ⟨R,P,f,hr,rfl,hf,hLit,hPar,he,?_,j,hE.symm ▸ hB⟩
      change weightsOk (scaled R P) ∧ |(r*g)/r|≤1 ∧ |(r*s)/r|≤1
      rw [mul_comm r g,mul_div_cancel_right₀ _ hr.ne',mul_comm r s,mul_div_cancel_right₀ _ hr.ne']
      refine ⟨hW.1,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;>
        nlinarith [sq_nonneg (g+1),sq_nonneg (g-1),sq_nonneg (s+1),sq_nonneg (s-1)]

#print axioms thermal
#print axioms book
end
end ColdStartV13.V0806BookThermal
