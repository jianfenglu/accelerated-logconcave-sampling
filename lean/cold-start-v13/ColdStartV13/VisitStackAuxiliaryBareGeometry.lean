import ColdStartV13.VisitStackAuxiliaryPreadjoint
import ColdStartV13.VisitCoefficientPhysicalChart
import ColdStartV13.VisitFreshActualPairChart

namespace ColdStartV13.VisitStackAuxiliaryBareGeometry
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitFreshActualPairChart ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitStackAuxiliaryPreadjoint
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientPhysicalChart
open ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.GaussianObservationTwo ColdStartV13.ClockTableHessian
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped ContDiff BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

def pick (k : Option Bool×Fin d) (w : X×B) : ℝ :=
  match k.1 with
  | none => w.1 k.2
  | some false => w.2.1 k.2
  | some true => w.2.2 k.2

def Vsrc (C : Data d) (x : X) (r g₁ g₂ : ℝ) (i : Clock C.p) (l : List (Clock C.p))
    (j : Fin (size C.p C.H)) (θ : X→B≃ᵐB) (y : ArraySpace (Total C.p C.H+1) d) : X×B :=
  let α := VisitCoefficientFreshPhysicalCenter.center C.frame x i l y
  let z := (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
  let U₀ := scaledPotential C.U C.a
  let μ₀ := gibbs U₀
  let Q := meanForce μ₀ U₀ (r*noiseScale g₁ g₂)
  let Q₀ := meanForce μ₀ U₀ r α
  preadjoint r g₁ g₂ (θ α) Q α Q₀ z

def Bsrc (C : Data d) (x : X) (r g₁ g₂ : ℝ) (i : Clock C.p) (l : List (Clock C.p))
    (j : Fin (size C.p C.H)) (θ : X→B≃ᵐB) (k : Option Bool×Fin d)
    (y : ArraySpace (Total C.p C.H+1) d) : ℝ :=
  pick k (Vsrc C x r g₁ g₂ i l j θ y)

theorem vector (C : Data d) (x : X) {r g₁ g₂ : ℝ} (hr : 0<r) (hr1 : r≤1) (hg : g₁^2+g₂^2<1)
    (i : Clock C.p) (l : List (Clock C.p)) (j : Fin (size C.p C.H))
    (u : Times) (θ : X→B≃ᵐB) (hθ : ∀x z,θ x z=z+correction C.frame hr hr1 u x z)
    : ContDiff ℝ 1 (Vsrc C x r g₁ g₂ i l j θ) := by
  let Y := ArraySpace (Total C.p C.H+1) d
  let α := fun y : Y=>VisitCoefficientFreshPhysicalCenter.center C.frame x i l y
  let z := fun y : Y=>(readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
  let U₀ := scaledPotential C.U C.a
  let μ := gibbs U₀
  let Θ := fun y : Y=>θ (α y) (z y)
  let m := fun y : Y=>α y+r • gainRead g₁ g₂ (Θ y)
  let q := meanForce μ U₀ (r*noiseScale g₁ g₂) ∘ m
  let q₀ := meanForce μ U₀ r ∘ α
  have hA : 90≤C.A := by have := C.hA;omega
  obtain ⟨θ',hθ',_,hΘ₀,_⟩ := actual_pair_chart hA C.k16 rfl C.cut C.hk hr hr1
    C.hU C.hsc C.hlip C.x₀ C.hmode u
  have he : θ'=θ := by
    funext w
    apply MeasurableEquiv.ext
    funext v
    exact (hθ' w v).trans (hθ w v).symm
  subst θ'
  have hα : ContDiff ℝ 1 α := (center_smooth C x i l).of_le (by simp)
  have hz : ContDiff ℝ 1 z := ((readBlock (d:=d) (noise j).castSucc).contDiff).prodMk
    ((readBlock (d:=d) (active j).castSucc).contDiff)
  have hΘ : ContDiff ℝ 1 Θ := (hΘ₀.of_le (by simp)).comp (hα.prodMk hz)
  have hm : ContDiff ℝ 1 m :=
    hα.add (((gainRead g₁ g₂).contDiff.comp hΘ).const_smul r)
  have hs : 0<noiseScale g₁ g₂ := by
    rw [noiseScale,gainNorm,Real.sq_sqrt (by positivity)]
    exact Real.sqrt_pos.mpr (sub_pos.mpr hg)
  have hq : ContDiff ℝ 1 q := (actual_physical_force_smooth C.hk C.pars.1 C.hU C.hsc C.hlip
    C.x₀ C.hmode (r*noiseScale g₁ g₂) (mul_pos hr hs) 1).comp hm
  have hq₀ : ContDiff ℝ 1 q₀ := (actual_physical_force_smooth C.hk C.pars.1 C.hU C.hsc C.hlip
    C.x₀ C.hmode r hr 1).comp hα
  let L : X→L[ℝ]B := along g₁ g₂
  have hAlong : ContDiff ℝ 1 (fun y : Y=>along g₁ g₂ (q y)) := by
    change ContDiff ℝ 1 ((L : X→B) ∘ q)
    exact L.contDiff.comp hq
  have hV : ContDiff ℝ 1 (fun y : Y=>(q y-q₀ y,r⁻¹ • (Θ y-z y)+along g₁ g₂ (q y))) :=
    (hq.sub hq₀).prodMk (((hΘ.sub hz).const_smul r⁻¹).add hAlong)
  exact hV

theorem source (C : Data d) (x : X) {r g₁ g₂ : ℝ} (hr : 0<r) (hr1 : r≤1) (hg : g₁^2+g₂^2<1)
    (i : Clock C.p) (l : List (Clock C.p)) (j : Fin (size C.p C.H))
    (u : Times) (θ : X→B≃ᵐB) (hθ : ∀x z,θ x z=z+correction C.frame hr hr1 u x z)
    (k : Option Bool×Fin d) :
    ContDiff ℝ 1 (Bsrc C x r g₁ g₂ i l j θ k) := by
  have hV := vector C x hr hr1 hg i l j u θ hθ
  rcases k with ⟨_|b,k⟩
  · exact (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin d=>ℝ) k).contDiff.comp hV.fst
  · cases b
    · exact (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin d=>ℝ) k).contDiff.comp hV.snd.fst
    · exact (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin d=>ℝ) k).contDiff.comp hV.snd.snd
end
end ColdStartV13.VisitStackAuxiliaryBareGeometry
#print axioms ColdStartV13.VisitStackAuxiliaryBareGeometry.vector
#print axioms ColdStartV13.VisitStackAuxiliaryBareGeometry.source
