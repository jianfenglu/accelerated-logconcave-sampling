import ColdStartV13.VisitRootMomentumInverse
namespace ColdStartV13.VisitMovingInverse
open Set Filter ContinuousLinearMap
open scoped Topology
noncomputable section
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- At a moving chart, reconstruct the full inverse space/time jet from
the exact invertible fibre. No time regularity of the inverse is assumed. -/
theorem moving_inverse_jet (B : P×E → E) (hB : ContDiff ℝ 2 B)
    (p : P) (z : E) (e : E ≃ E) (he : ∀ y, e y = B (p,y))
    (hI : DifferentiableAt ℝ e.symm (e z)) :
    ∃ I : P×E → E, I (p,B (p,z)) = z ∧
      (∀ᶠ y in 𝓝 (p,B (p,z)), B (y.1,I y) = y.2) ∧
      ContDiffAt ℝ 2 I (p,B (p,z)) ∧
      ∀ (dp : P) (db : E), fderiv ℝ I (p,B (p,z)) (dp,db) =
        fderiv ℝ e.symm (e z) (db-fderiv ℝ B (p,z) (dp,0)) := by
  let D := fderiv ℝ B (p,z)
  let Z := D.comp (inr ℝ P E)
  let T := D.comp (inl ℝ P E)
  let S := fderiv ℝ e.symm (e z)
  have hD : HasFDerivAt B D (p,z) := (hB.differentiable (by norm_num) _).hasFDerivAt
  have hP : HasFDerivAt (fun y : E => (p,y)) (inr ℝ P E) z := (hasFDerivAt_const p z).prodMk (hasFDerivAt_id z)
  have hZ : HasFDerivAt e Z z := (hD.comp z hP).congr_of_eventuallyEq (Eventually.of_forall he)
  have hS : HasFDerivAt e.symm S (e z) := hI.hasFDerivAt
  have hLS : S.comp Z = ContinuousLinearMap.id ℝ E := by
    have h := hS.comp z hZ
    have hh : HasFDerivAt (fun a : E => a) (S.comp Z) z :=
      h.congr_of_eventuallyEq (Eventually.of_forall (fun a => (e.symm_apply_apply a).symm))
    exact hh.unique (hasFDerivAt_id z)
  have hRS : Z.comp S = ContinuousLinearMap.id ℝ E := by
    have hZ' : HasFDerivAt e Z (e.symm (e z)) := by simpa using hZ
    have h := hZ'.comp (e z) hS
    have hh : HasFDerivAt (fun a : E => a) (Z.comp S) (e z) :=
      h.congr_of_eventuallyEq (Eventually.of_forall (fun a => (e.apply_symm_apply a).symm))
    exact hh.unique (hasFDerivAt_id (e z))
  let J : E ≃L[ℝ] E := {
    toLinearEquiv := {
      toLinearMap := Z.toLinearMap
      invFun := S
      left_inv := fun x => congrArg (fun L : E →L[ℝ] E => L x) hLS
      right_inv := fun y => congrArg (fun L : E →L[ℝ] E => L y) hRS }
    continuous_toFun := Z.continuous
    continuous_invFun := S.continuous }
  let K := (ContinuousLinearEquiv.refl ℝ P).skewProd J T
  let F := fun u : P×E => (u.1,B u)
  have hF : ContDiff ℝ 2 F := contDiff_fst.prodMk hB
  have hK : HasFDerivAt F K.toContinuousLinearMap (p,z) := by
    have hh := hasFDerivAt_fst.prodMk hD
    apply hh.congr_fderiv
    apply ContinuousLinearMap.ext
    intro y
    change (y.1,D y) = (y.1,Z y.2+T y.1)
    congr 1
    change D y = D (0,y.2)+D (y.1,0)
    rw [← map_add]
    simp
  have hK' := hF.contDiffAt.hasStrictFDerivAt' hK (by norm_num)
  let G := hF.contDiffAt.localInverse hK (by norm_num)
  let I := fun y : P×E => (G y).2
  have hG : ContDiffAt ℝ 2 G (F (p,z)) := hF.contDiffAt.to_localInverse hK (by norm_num)
  have hGI : HasFDerivAt G K.symm.toContinuousLinearMap (F (p,z)) := hK'.to_localInverse.hasFDerivAt
  have hG₀ : G (F (p,z)) = (p,z) := hK'.localInverse_apply_image
  have hG' : ∀ᶠ y in 𝓝 (F (p,z)), F (G y) = y := hK'.eventually_right_inverse
  refine ⟨I,congrArg Prod.snd hG₀,?_, contDiffAt_snd.comp _ hG,?_⟩
  · filter_upwards [hG'] with y hy
    have h₁ : (G y).1 = y.1 := (congrArg Prod.fst hy : (F (G y)).1 = y.1)
    have h₂ : B (G y) = y.2 := congrArg Prod.snd hy
    rw [← h₁]
    exact h₂
  · intro dp db
    have hI' : HasFDerivAt I ((snd ℝ P E).comp K.symm.toContinuousLinearMap) (p,B (p,z)) :=
      hasFDerivAt_snd.comp _ hGI
    rw [hI'.fderiv]
    rfl
end
end ColdStartV13.VisitMovingInverse
#print axioms ColdStartV13.VisitMovingInverse.moving_inverse_jet

namespace ColdStartV13.VisitRootMomentumInverse
open Set MeasureTheory Filter
open scoped Topology BigOperators
open ColdStartV13.ImplicitRowMap ColdStartV13.QuadratureFit ColdStartV13.Quadrature
open ColdStartV13.InitialRow ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.QuadratureError ColdStartV13.QuadratureFitTransfer
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitArrayConditioning
open ColdStartV13.GibbsCurvature ColdStartV13.Precision
open ColdStartV13.VisitContinuousReadoutGrowth ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonMomentStep
open ColdStartV13.ComparisonTableTree.Frame ColdStartV13.GainActualForwardClock
open ColdStartV13.ForceMixing
noncomputable section

theorem primitiveWeight_contDiff_two (p : ℕ) (hp : 1 ≤ p) (j : Clock p) :
    ContDiff ℝ 2 (fun v => primitiveWeight p hp v j) := by
  let i : Grid (gridN p) := ⟨j.val, by rw [order_gridN p hp]; exact j.isLt⟩
  let P := weightedFit (gridN p) (2^p) (Pi.single i 1)
  let F := fun v : ℝ => ∫ x in (0:ℝ)..v, P.eval x
  have hP : ContDiff ℝ 1 (fun x : ℝ => P.eval x) := by
    induction P using Polynomial.induction_on' with
    | add f g hf hg => simpa using hf.add hg
    | monomial n a => simpa using (contDiff_const (c:=a)).mul ((contDiff_id (E:=ℝ)).pow n)
  have hF (v : ℝ) : HasDerivAt F (P.eval v) v := intervalIntegral.integral_hasDerivAt_right
    (hP.continuous.intervalIntegrable _ _) hP.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    hP.continuous.continuousAt
  have hs : ContDiff ℝ 2 F := by
    rw [show (2 : WithTop ℕ∞) = 1+1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun x => (hF x).differentiableAt,by simp,by simpa only [funext fun x => (hF x).deriv] using hP⟩
  exact contDiff_const.mul hs

def initialMomentumAt {p d : ℕ} {q L : ℝ} (F : Frame p q L (Space d)) (hp : 1 ≤ p)
    (y : (ℝ×Space d)×Space d) : Space d :=
  y.2 - ∑ j, primitiveWeight p hp y.1.1 j • F.force (rootRadius p j) (F.rootSolve y.1.2 y.2 j)

theorem initialMomentumAt_contDiff {p d : ℕ} {q L : ℝ} (F : Frame p q L (Space d)) (hp : 1 ≤ p)
    (hF : ∀ j, ContDiff ℝ 2 (F.force (rootRadius p j))) : ContDiff ℝ 2 (initialMomentumAt F hp) := by
  have hR : ContDiff ℝ 2 (fun y : (ℝ×Space d)×Space d => rootRight p y.1.2 y.2) := by
    apply contDiff_pi.mpr
    intro i
    exact (contDiff_snd.comp contDiff_fst).add (contDiff_snd.const_smul _)
  have hT := solve_contDiff (rootMatrix p) (fun i => F.force (rootRadius p i))
    F.root_force_lip hF (by norm_num : (2 : WithTop ℕ∞) ≠ 0) F.root_row F.root_contract
  refine contDiff_snd.sub (ContDiff.sum fun j _ => ?_)
  exact ((primitiveWeight_contDiff_two p hp j).comp (contDiff_fst.comp contDiff_fst)).smul
    ((hF j).comp ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Clock p => Space d) j).contDiff.comp
      (hT.comp hR)))

theorem actual_moving_initial_inverse_jet {d A K s : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) (hCut : A^2 ≤ K)
    {U : Space d → ℝ} (hk : 1 ≤ κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀ ≤ U x) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) (x z : Space d) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1

    let B := initialMomentumAt F hp
    ∃ (e : Space d ≃ Space d) (I : (ℝ×Space d)×Space d → Space d),
      (∀ w, e w = B ((v,x),w)) ∧ I ((v,x),B ((v,x),z)) = z ∧
      (∀ᶠ y in 𝓝 ((v,x),B ((v,x),z)), B (y.1,I y) = y.2) ∧
      ContDiffAt ℝ 2 I ((v,x),B ((v,x),z)) ∧
      ∀ (dt : ℝ) (dx db : Space d),
        fderiv ℝ I ((v,x),B ((v,x),z)) ((dt,dx),db) =
          fderiv ℝ e.symm (e z) (db-fderiv ℝ B ((v,x),z) ((dt,dx),0)) := by
  intro F hp B
  obtain ⟨e,he,_,_,hInv⟩ := actual_initial_momentum_diffeomorphism (depth:=0) hA hK hdy hCut
    hk hSC hU hLip x₀ hmode v hv
  have hD (r : ℝ) (hr : 0<r) : ContDiff ℝ 2 (F.force r) := by
    let V := scaledPotential U (a A K)
    let ff := meanForce (gibbs V) V
    have hC : ContDiffOn ℝ 2 (Function.uncurry ff) (Ioi (0:ℝ) ×ˢ (univ : Set (Space d))) :=
      actual_meanForce_joint_smooth hk (a_pos (A:=A) (K:=K) (by omega : 1 ≤ K)) hU hSC hLip x₀ hmode 2
    have he : F.force = ff := by
      unfold F posteriorFrame scheduledFrame
      generalize scheduled_row_inputs hA hK hdy hCut = c
      rcases c with ⟨_,_,_,_,_,_,_⟩
      rfl
    rw [he,← contDiffOn_univ]
    let g : Space d → ℝ × Space d := fun y => (r,y)
    have hg : ContDiff ℝ 2 g := contDiff_const.prodMk contDiff_id
    have hmaps : MapsTo g univ (Ioi (0:ℝ) ×ˢ (univ : Set (Space d))) := fun _ _ => ⟨hr,mem_univ _⟩
    change ContDiffOn ℝ 2 ((Function.uncurry ff) ∘ g) univ
    exact hC.comp hg.contDiffOn hmaps
  have hB : ContDiff ℝ 2 B := initialMomentumAt_contDiff F hp (fun j => hD _ (rootRadius_bounds (s*A) j).1)
  have h : DifferentiableAt ℝ (e x).symm ((e x) z) := by
    have hc : ContDiff ℝ 2 (fun w : Space d => (e x).symm w) :=
      hInv.comp (contDiff_const.prodMk contDiff_id)
    exact hc.differentiable (by norm_num) _
  obtain ⟨I,h₀,h₁,h₂,h₃⟩ := ColdStartV13.VisitMovingInverse.moving_inverse_jet B hB (v,x) z (e x) (he x) h
  exact ⟨e x,I,he x,h₀,h₁,h₂,fun dt dx db => h₃ (dt,dx) db⟩
end
end ColdStartV13.VisitRootMomentumInverse
#print axioms ColdStartV13.VisitRootMomentumInverse.actual_moving_initial_inverse_jet

