import ColdStartV13.VisitRecursiveGaussian
import ColdStartV13.VisitAuxiliaryContraction
import ColdStartV13.GainJointSkewFlow

/-! The recursive conditional Gaussian program instantiated by the true
posterior force, signed comparison coefficients, and jointly Borel
exact skew. This is a comparison-law result, not the point-query error. -/
namespace ColdStartV13.VisitRecursiveGaussianActual

open ColdStartV13.VisitRecursiveGaussian ColdStartV13.VisitNormalizedProgram
open ColdStartV13.VisitAuxiliaryContraction ColdStartV13.VisitAuxClock
open ColdStartV13.VisitController ColdStartV13.VisitStorageBridge ColdStartV13.VisitGrid
open ColdStartV13.VisitScales ColdStartV13.VisitShift ColdStartV13.VisitArrayConditioning
open ColdStartV13.ImplicitRowMap ColdStartV13.ComparisonImpulseGrowth
open ColdStartV13.GainActualForwardClock ColdStartV13.GainJointSkewFlow
open ColdStartV13.GainSkewScalar ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

noncomputable section

structure SourcePrior (d : ℕ) where
  U : Space d→ℝ
  κ : ℝ
  kappa_ge : 1≤κ
  differentiable : ContDiff ℝ 1 U
  stronglyConvex : StrongConvexOn Set.univ κ⁻¹ U
  gradientLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖
  mode : Space d
  mode_min : ∀ x, U mode≤U x

variable {A K s d : ℕ}

def SourcePrior.force (U : SourcePrior d) (A K : ℕ) : ℝ→Space d→Space d :=
  let F := scaledPotential U.U (Precision.a A K)
  meanForce (gibbs F) F

def localRightSide {cfg : Config (s*A) d}
    (P₀ : History (s*A) d × (Space d×Space d)) (j : Cube (s*A)) : Space d :=
  let Q := Precision.q A K
  let R₀ := R Q (cfg.row.radius*cfg.row.speed)
  P₀.1.1 + (cfg.row.radius*tAt (s*A) R₀ j) • P₀.2.1 +
    (cfg.row.radius*θAt (s*A) R₀ (Precision.bits A K s) j) • P₀.2.2

theorem localRightSide_continuous {cfg : Config (s*A) d} :
    Continuous (localRightSide (K:=K) (cfg:=cfg)) := by
  apply continuous_pi
  intro j
  let D := History (s*A) d × (Space d×Space d)
  have h₀ : Continuous (fun t : D => t.1.1) := continuous_fst.comp continuous_fst
  have h₁ : Continuous (fun t : D => t.2.1) := continuous_fst.comp continuous_snd
  have h₂ : Continuous (fun t : D => t.2.2) := continuous_snd.comp continuous_snd
  let R₀ := R (Precision.q A K) (cfg.row.radius*cfg.row.speed)
  let t₀ : ℝ := cfg.row.radius*tAt (s*A) R₀ j
  let z₀ : ℝ := cfg.row.radius*θAt (s*A) R₀ (Precision.bits A K s) j
  exact (h₀.add ((continuous_const (y:=t₀)).smul h₁)).add
    ((continuous_const (y:=z₀)).smul h₂)

variable (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)

include hA hK hdy hcut in
theorem source_comparison_exists {n : ℕ} {cfg : Config (s*A) d}
    (live : Live A K s d n cfg) (U : SourcePrior d) :
    let Q := Precision.q A K
    let L : ℝ := Precision.bits A K s
    ∃ C : History (s*A) d × (Space d×Space d) → Cube (s*A) → Space d,
      Measurable C ∧ ∀ P j, C P j = localRightSide (K:=K) (cfg:=cfg) P j +
        ∑ i, cubeMatrix Q L cfg j i • U.force A K (cubeWidth Q L cfg i) (C P i) := by
  intro Q L
  let a := Precision.a A K
  have ha : 0<a := Precision.a_pos (by omega)
  let a₀ : NNReal := ⟨a,ha.le⟩
  let L₀ : NNReal := ⟨auxRowBound (s*A) Q,auxRowBound_nonneg _ _⟩
  let f := fun i => U.force A K (cubeWidth Q L cfg i)
  have hf (i : Cube (s*A)) : LipschitzWith a₀ (f i) := by
    have hWidths := live_cube_width live hA hK hdy hcut i
    exact actual_meanForce_lipschitz U.kappa_ge ha U.differentiable U.stronglyConvex U.gradientLip
      U.mode U.mode_min (cubeWidth Q L cfg i) hWidths.1 hWidths.2
  have hRow : ∀ j, ∑ i, |cubeMatrix Q L cfg j i|≤(L₀:ℝ) :=
    live_cube_rows live hA hK hdy hcut
  have hSmall : a₀*L₀<1 := NNReal.coe_lt_coe.mp (auxiliary_contraction_numeric hA hK hdy hcut)
  let S := solve (cubeMatrix Q L cfg) f hf hRow hSmall
  let C := S ∘ localRightSide (K:=K) (cfg:=cfg)
  have hS : Measurable S := (solve_lipschitz _ _ hf hRow hSmall).continuous.measurable
  refine ⟨C,hS.comp (localRightSide_continuous (K:=K) (cfg:=cfg)).measurable,fun P j => ?_⟩
  exact congrFun (solve_eq _ _ hf hRow hSmall (localRightSide (K:=K) (cfg:=cfg) P)) j

def actualClock {n : ℕ} {cfg : Config (s*A) d}
    (live : Live A K s d n cfg) (U : SourcePrior d) : GaussianClock d := Classical.choice (by
  obtain ⟨hr,hr1,hδ,_,hR,_,hR1,_⟩ := live_geometry live hA hK hdy hcut
  have hδ' : 0<cfg.row.speed := by linarith
  obtain ⟨hs,hs1,_⟩ := local_clock_gain hR hR1
  have ha := Precision.a_pos (A:=A) (K:=K) (by omega)
  obtain ⟨_,_,_,_,Ψ,_,_,hMeas,hLaw⟩ :=
    v13_joint_scalar_skew_flow U.kappa_ge ha hr hr1 U.differentiable U.stronglyConvex
      U.gradientLip U.mode U.mode_min hs hs1 cfg.row.speed hδ'
  have h₁ : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  exact ⟨⟨Function.uncurry (Ψ 1),(hMeas 1 h₁).continuous.measurable,hLaw 1 h₁⟩⟩)

def actualModel (U : SourcePrior d) : ComparisonModel A K s d where
  comparison := fun live => (source_comparison_exists hA hK hdy hcut live U).choose
  comparison_measurable := fun live => (source_comparison_exists hA hK hdy hcut live U).choose_spec.1
  clock := fun live => actualClock hA hK hdy hcut live U

theorem actual_comparison_equation {n : ℕ} {cfg : Config (s*A) d}
    (live : Live A K s d n cfg) (U : SourcePrior d) (P : History (s*A) d × (Space d×Space d))
    (j : Cube (s*A)) :
    let Q := Precision.q A K
    let L : ℝ := Precision.bits A K s
    let C := (actualModel hA hK hdy hcut U).comparison live
    C P j = localRightSide (K:=K) (cfg:=cfg) P j +
      ∑ i, cubeMatrix Q L cfg j i • U.force A K (cubeWidth Q L cfg i) (C P i) := by
  exact (source_comparison_exists hA hK hdy hcut live U).choose_spec.2 P j

def actualProgram (U : SourcePrior d) (k n : ℕ) {cfg : Config (s*A) d}
    (live : Live A K s d n cfg) (hDepth : n+k+1=K/2) :
    CertifiedReturn (History (s*A) d) d :=
  compile (actualModel hA hK hdy hcut U) hA hK hdy hcut k n cfg live hDepth

/-- All recursively supplied child laws are discharged by recursion,
rather than separately assumed at each actual node. -/
theorem actual_program_normalized (U : SourcePrior d) (k n : ℕ) {cfg : Config (s*A) d}
    (live : Live A K s d n cfg) (hDepth : n+k+1=K/2) (h : History (s*A) d) :
    let C := actualProgram hA hK hdy hcut U k n live hDepth
    C.law.map (C.run ∘ Prod.mk h)=stdGaussian (Space d) :=
  (actualProgram hA hK hdy hcut U k n live hDepth).normalized h

end
end ColdStartV13.VisitRecursiveGaussianActual
