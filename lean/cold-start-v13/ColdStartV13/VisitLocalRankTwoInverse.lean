import ColdStartV13.VisitLocalActualRayEnvelope
import ColdStartV13.GainActualForwardClock
namespace ColdStartV13.VisitLocalRankTwoInverse
open Set MeasureTheory Real Finset
open ColdStartV13.ImplicitRowMap ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.VisitShift ColdStartV13.Quadrature ColdStartV13.QuadratureError
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.VisitScales
open private psize sizes_le thetaW_bound thetaG_bound from ColdStartV13.VisitCoefficients
open scoped NNReal BigOperators
set_option maxHeartbeats 450000
noncomputable section

def crossRow (p : ℕ) (r δ R L u v z : ℝ) (i : Cube p) : Cube p → ℝ :=
  (r*tAt p R i) • thetaW p r δ R L u v z + (r*θAt p R L i) • thetaG p r δ R L u z

theorem crossRow_bound {p : ℕ} {r δ R L u v z : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hδ : 1/2 ≤ δ)
    (hR : 0 < R) (hRhi : R ≤ 1/2) (hL : 2 ≤ L) (hα : (psize p:ℝ)*alpha p R ≤ L)
    (hM : L^3 ≤ √(psize p:ℝ)) (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1)
    (hz : z∈Icc (0:ℝ) 1) (j : Cube p) :
    normRow (crossRow p r δ R L u v z j) ≤ 112*(r*δ)/(R^2*L) := by
  have hδ0 : 0 ≤ δ := by linarith
  have hL0 : 0 < L := by linarith
  have hgeom := geometry hR hRhi hL j
  have ht := hgeom.time_hi.trans (endpoint_le_one R)
  have hθ := hgeom.angle.trans (by rw [div_le_one hL0]; nlinarith)
  obtain ⟨s1,s2,s3,s4⟩ := sizes_le hR hRhi hL hM
  have A := thetaW_bound hr hδ0 hR hL0 hα hu hv hz
    (u:=u) (v:=v) (z:=z)
  have B := thetaG_bound (p:=p) (R:=R) hr hδ0 hL0 hu hz (u:=u) (z:=z)
  change normRow ((r*tAt p R j) • thetaW p r δ R L u v z +
    (r*θAt p R L j) • thetaG p r δ R L u z) ≤ _
  apply (normRow_add _ _).trans
  rw [normRow_smul, normRow_smul, abs_mul r, abs_mul r, abs_of_nonneg hr, abs_of_nonneg hgeom.time_lo]
  have ha := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr ht)
    (normRow_nn (thetaW p r δ R L u v z))
  have hb := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr hθ)
    (normRow_nn (thetaG p r δ R L u z))
  apply (add_le_add ha hb).trans
  have hh := mul_le_mul_of_nonneg_left (add_le_add A B) hr
  rw [mul_add] at hh
  apply hh.trans
  let E := 1/(R^2*L)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have h1 : r*(24*L/√(psize p:ℝ)) ≤ (2*δ)*(24*E) := by
    rw [show 24*L/√(psize p:ℝ) = 24*(L/√(psize p:ℝ)) by ring]
    exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left s1 (by norm_num)) (by positivity) (by positivity)
  have h2 : δ/(R^2/L)*(16*L/√(psize p:ℝ)) ≤ δ*(16*E) := by
    rw [show δ/(R^2/L)*(16*L/√(psize p:ℝ)) =
      δ*(16*(L/((R^2/L)*√(psize p:ℝ)))) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s2 (by norm_num)) hδ0
  have h3 : δ*(16/(psize p:ℝ)) ≤ δ*(16*E) := by
    rw [show 16/(psize p:ℝ) = 16*((1:ℝ)/(psize p:ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s3 (by norm_num)) hδ0
  have h4 : r*(R^2/L)*(16/√(psize p:ℝ)) ≤ (2*δ)*(16*E) := by
    rw [show r*(R^2/L)*(16/√(psize p:ℝ)) = r*(16*((R^2/L)/√(psize p:ℝ))) by ring]
    exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left s4 (by norm_num)) (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) (add_le_add h3 h4)) hr).trans_eq
    (by unfold E; ring)


def localInverseMatrix (p : ℕ) (r q L : ℝ) (u : UBox) (i j : Cube p) : ℝ :=
  localMatrix p q L r i j - crossRow p r (1/2) (q^2) L u.1 u.2.1 u.2.2 i j

theorem local_inverse_row_bound {p : ℕ} {r q L : ℝ} (hr : 0<r) (hr1 : r≤1)
    (hq : 0<q) (hQ : q^2≤1/2) (hL : 2≤L) (hα : (psize p:ℝ)*alpha p (q^2) ≤ L)
    (hM : L^3 ≤ √(psize p:ℝ)) (u : UBox) (i : Cube p) :
    ∑ j, |localInverseMatrix p r q L u i j| ≤ rowBound p q := by
  have h1 := coefficient_bound hr.le hr1 (le_refl (1/2:ℝ)) (sq_pos_of_pos hq) hQ hL hα hM i
  have h2 := crossRow_bound hr.le hr1 (le_refl (1/2:ℝ)) (sq_pos_of_pos hq) hQ hL hα hM
    u.1.2 u.2.1.2 u.2.2.2 i
  have b : 112*(r*(1/2))/((q^2)^2*L) + 112*(r*(1/2))/((q^2)^2*L) ≤ 112/q^4 := by
    have hq4 : 0<q^4 := by positivity
    rw [← pow_mul, show 2*2=4 by norm_num]
    rw [← add_div,div_le_div_iff₀ (mul_pos hq4 (by linarith)) hq4]
    nlinarith [mul_le_mul_of_nonneg_right (show 112*r≤112*L by linarith) hq4.le]
  calc
    _ ≤ ∑ _ : Cube p, (112/q^4) := by
      refine sum_le_sum fun j _ => (abs_sub _ _).trans ?_
      exact (add_le_add ((abs_coordinate_le_row _ j).trans h1) ((abs_coordinate_le_row _ j).trans h2)).trans b
    _ = _ := by simp [rowBound]

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def rowRead (w : I → ℝ) (f : I → E → E) (Y : I→E) := ∑ i, w i • f i (Y i)
def readPair (u v : I→ℝ) (f : I→E→E) (Y : I→E) := (rowRead u f Y,rowRead v f Y)
def rightTwo (s t : I→ℝ) (x : E) (b : E×E) (i : I) := x+s i • b.1+t i • b.2
def minusTwo (A : I→I→ℝ) (s t u v : I→ℝ) (i j : I) := A i j - (s i*u j+t i*v j)

omit [CompleteSpace E] in
theorem residual_two (A : I→I→ℝ) (s t u v : I→ℝ) (f : I→E→E) (Y : I→E) (i : I) :
    ImplicitRowMap.residual (minusTwo A s t u v) f Y i =
      ImplicitRowMap.residual A f Y i + s i • rowRead u f Y + t i • rowRead v f Y := by
  simp only [ImplicitRowMap.residual,Pi.sub_apply,feedback,minusTwo,sub_smul,add_smul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,rowRead,Finset.smul_sum,mul_smul]
  abel

def blockEquiv (A : I→I→ℝ) (s t u v : I→ℝ) (f : I→E→E) {a L : NNReal}
    (hf : ∀ j, LipschitzWith a (f j)) (hA : ∀ i, ∑ j, |A i j| ≤ (L:ℝ))
    (hB : ∀ i, ∑ j, |minusTwo A s t u v i j| ≤ (L:ℝ)) (hc : a*L<1) (x : E) : (E×E) ≃ (E×E) where
  toFun b := b+readPair u v f (solve A f hf hA hc (rightTwo s t x b))
  invFun b := b-readPair u v f (solve (minusTwo A s t u v) f hf hB hc (rightTwo s t x b))
  left_inv b := by
    let B := minusTwo A s t u v
    let Y := solve A f hf hA hc (rightTwo s t x b)
    have h : ImplicitRowMap.residual A f Y = rightTwo s t x b := residual_solve _ _ _ _ _ _
    have h' : ImplicitRowMap.residual B f Y = rightTwo s t x (b+readPair u v f Y) := by
      funext i
      rw [residual_two,congrFun h i]
      simp only [rightTwo,Prod.fst_add,Prod.snd_add,smul_add,readPair]
      abel
    change b+readPair u v f Y-readPair u v f (solve B f hf hB hc (rightTwo s t x (b+readPair u v f Y))) = b
    rw [← h',solve_residual]
    exact add_sub_cancel_right _ _
  right_inv b := by
    let B := minusTwo A s t u v
    let Y := solve B f hf hB hc (rightTwo s t x b)
    have h : ImplicitRowMap.residual B f Y = rightTwo s t x b := residual_solve _ _ _ _ _ _
    have h' : ImplicitRowMap.residual A f Y = rightTwo s t x (b-readPair u v f Y) := by
      funext i
      have hi := congrFun h i
      rw [residual_two] at hi
      simp only [rightTwo,Prod.fst_sub,Prod.snd_sub,smul_sub,readPair]
      simp only [rightTwo] at hi
      abel_nf at hi ⊢
      rw [← hi]
      abel
    change b-readPair u v f Y+readPair u v f (solve A f hf hA hc (rightTwo s t x (b-readPair u v f Y))) = b
    rw [← h',solve_residual]
    exact sub_add_cancel _ _

omit [CompleteSpace E] in
theorem readTwo_smooth (u v : I→ℝ) (f : I→E→E) (hF : ∀ i, ContDiff ℝ 2 (f i)) :
    ContDiff ℝ 2 (readPair u v f) := by
  have h (w : I→ℝ) : ContDiff ℝ 2 (rowRead w f) :=
    ContDiff.sum (fun i _ => ((hF i).comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => E) i).contDiff).const_smul _)
  exact (h u).prodMk (h v)

theorem blockEquiv_joint_jets (A : I→I→ℝ) (s t u v : I→ℝ) (f : I→E→E) {a L : NNReal}
    (hf : ∀ j, LipschitzWith a (f j)) (hsf : ∀ i, ContDiff ℝ 2 (f i))
    (hA : ∀ i, ∑ j, |A i j| ≤ (L:ℝ))
    (hB : ∀ i, ∑ j, |minusTwo A s t u v i j| ≤ (L:ℝ)) (hc : a*L<1) :
    let e := blockEquiv A s t u v f hf hA hB hc
    ContDiff ℝ 2 (fun y : E×(E×E) => e y.1 y.2) ∧
    ContDiff ℝ 2 (fun y : E×(E×E) => (e y.1).symm y.2) := by
  intro e
  have hR : ContDiff ℝ 2 (fun y : E×(E×E) => rightTwo s t y.1 y.2) := by
    apply contDiff_pi.mpr
    intro j
    exact (contDiff_fst.add ((contDiff_fst.comp contDiff_snd).const_smul _)).add
      ((contDiff_snd.comp contDiff_snd).const_smul _)
  have hF := solve_contDiff A f hf hsf (by norm_num) hA hc
  have hI := solve_contDiff _ f hf hsf (by norm_num) hB hc
  have hW := readTwo_smooth u v f hsf
  exact ⟨contDiff_snd.add (hW.comp (hF.comp hR)),contDiff_snd.sub (hW.comp (hI.comp hR))⟩

open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonMomentStep
open ColdStartV13.GainActualForwardClock ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GibbsCurvature ColdStartV13.Precision ColdStartV13.ForceMixing
open ColdStartV13.ComparisonTableTree.Frame
theorem actual_local_block_diffeomorphism_pair {d depth A K s : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) (hCut : A^2 ≤ K)
    {U : Space d → ℝ} (hk : 1 ≤ κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀ ≤ U x) (ω : Ray (s*A) depth) (u : UBox) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let r := radius (Precision.q A K) ω.2.1 (rayPath ω)

    ∃ e : Space d → (Space d×Space d) ≃ (Space d×Space d),
      (∀ g₁ g₂ (z : Input p (depth+1) d), actualLocalReadout F g₁ g₂ ω u z =
        e (centerRay F g₁ g₂ ω z) (actualW ω z,actualG g₁ g₂ ω z)) ∧
      (∀ x b, e x b = (b.1 + ∑ i, thetaW p r (1/2) ((Precision.q A K)^2) (bits A K s)
        u.1 u.2.1 u.2.2 i • F.force (r*scale p ((Precision.q A K)^2) (bits A K s) i)
        (F.localSolve r (radius_bounds F.q_pos F.q_ceil ω.2.1 (rayPath ω)).1
          (radius_bounds F.q_pos F.q_ceil ω.2.1 (rayPath ω)).2 x b.1 b.2 i),
        b.2 + ∑ i, thetaG p r (1/2) ((Precision.q A K)^2) (bits A K s)
        u.1 u.2.2 i • F.force (r*scale p ((Precision.q A K)^2) (bits A K s) i)
        (F.localSolve r (radius_bounds F.q_pos F.q_ceil ω.2.1 (rayPath ω)).1
          (radius_bounds F.q_pos F.q_ceil ω.2.1 (rayPath ω)).2 x b.1 b.2 i))) ∧
      ContDiff ℝ 2 (fun y : Space d×(Space d×Space d) => e y.1 y.2) ∧
      ContDiff ℝ 2 (fun y : Space d×(Space d×Space d) => (e y.1).symm y.2) := by
  intro p F r
  let q := Precision.q A K
  let L := (bits A K s:ℝ)
  have hr := radius_bounds F.q_pos F.q_ceil ω.2.1 (rayPath ω)
  let s₀ := fun i => r*tAt p (q^2) i
  let s₁ := fun i => r*θAt p (q^2) L i
  let w₀ := thetaW p r (1/2) (q^2) L u.1 u.2.1 u.2.2
  let w₁ := thetaG p r (1/2) (q^2) L u.1 u.2.2
  let f := fun i : Cube p => F.force (r*scale p (q^2) L i)
  let M := localMatrix p q L r
  have hb : (F.localBound:ℝ) = rowBound p q := by
    unfold F posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut = c
    rcases c with ⟨_,_,_,_,_,_,_⟩
    rfl
  have hh := scheduled_row_inputs hA hK hdy hCut
  have hB (i : Cube p) : ∑ j, |minusTwo M s₀ s₁ w₀ w₁ i j| ≤ (F.localBound:ℝ) := by
    rw [hb]
    exact local_inverse_row_bound hr.1 hr.2 F.q_pos F.q_ceil F.L_floor hh.2.2.2.2.1 hh.2.2.2.2.2.1 u i
  let e := blockEquiv M s₀ s₁ w₀ w₁ f (F.local_force_lip hr.1 hr.2) (F.local_row r hr.1 hr.2) hB F.local_contract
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
  have hsf (i : Cube p) : ContDiff ℝ 2 (f i) := hD _ (mul_pos hr.1
    (scale_bounds (p:=p) (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor i).1)
  exact ⟨e,fun _ _ _ => rfl,fun _ _ => rfl,blockEquiv_joint_jets _ _ _ _ _ _ (F.local_force_lip hr.1 hr.2)
    hsf (F.local_row r hr.1 hr.2) hB F.local_contract⟩

end
end ColdStartV13.VisitLocalRankTwoInverse
#print axioms ColdStartV13.VisitLocalRankTwoInverse.local_inverse_row_bound

#print axioms ColdStartV13.VisitLocalRankTwoInverse.actual_local_block_diffeomorphism_pair
