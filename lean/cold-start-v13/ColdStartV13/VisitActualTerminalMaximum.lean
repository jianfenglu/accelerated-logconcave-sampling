import ColdStartV13.VisitCreatorScopeBudget
import ColdStartV13.VisitTerminalForceRMS
import ColdStartV13.V13PosteriorForce

open private scaled_strongConvexOn from ColdStartV13.V13PosteriorForce

/-! Terminal force and correction on the original paired state.
The weighted maximum is taken over its literal raw/canonical terminal
errors, not over a surrogate comparison force. -/
namespace ColdStartV13.VisitActualTerminalMaximum

open MeasureTheory InnerProductSpace WithLp
open ColdStartV13.VisitCanonicalAuxiliary ColdStartV13.VisitSourceCreator
open ColdStartV13.VisitCreatorAncestry ColdStartV13.VisitCanonicalTreeEnvelope
open ColdStartV13.VisitCreatorScopeBudget ColdStartV13.VisitCoupledDiscrepancy
open ColdStartV13.VisitTerminalForceRMS ColdStartV13.VisitRMS ColdStartV13.VisitController
open ColdStartV13.VisitStorageBridge ColdStartV13.VisitDeterministicDraws ColdStartV13.VisitGrid
open ColdStartV13.VisitRetainedAbsoluteMass ColdStartV13.VisitAuxiliaryContraction
open ColdStartV13.VisitArrayConditioning ColdStartV13.GibbsCurvature
open ColdStartV13.GainFieldLipschitz ColdStartV13.GainActualForwardClock
open ColdStartV13.VisitWeightedMaximum ColdStartV13.VisitScheduledAccuracy
open scoped BigOperators ENNReal NNReal

noncomputable section

variable {A K s d n : ℕ} {cfg : Config (s*A) d}
variable {Ω : Type*} [MeasurableSpace Ω]

def rawPosition (z : State cfg) : Space d := toLp 2 z.raw.row.center

def positionError (z : State cfg) : Space d := rawPosition z-z.comparison.1

def scopeQ (P : Parameters A K s d) (z : State cfg) (j : Fin cfg.row.refs.length) : Space d :=
  toLp 2 (VisitSourceCreator.storedForce P cfg z.comparison (cfg.row.refs.get j).1)

theorem position_error_eq (P : Parameters A K s d) (z : State cfg) :
    positionError z=currentError P z-∑ j, (cfg.row.refs.get j).2 • scopeQ P z j := by
  have hRefs : (eraseCfg z.raw).row.refs=(eraseCfg cfg).row.refs :=
    congrArg (fun c : Config (s*A) d => c.row.refs) z.sameShape
  change z.raw.row.refs=cfg.row.refs at hRefs
  have hC : toLp 2 (correction z.raw.row (VisitSourceCreator.storedForce P cfg z.comparison)) =
      ∑ j, (cfg.row.refs.get j).2 • scopeQ P z j := by
    unfold correction
    rw [hRefs]
    let f := fun aw : Addr (s*A)×ℝ => aw.2 • VisitSourceCreator.storedForce P cfg z.comparison aw.1
    have he : List.ofFn (f ∘ cfg.row.refs.get) = cfg.row.refs.map f := by
      rw [← List.map_ofFn,List.ofFn_get]
    change WithLp.toLp 2 ((cfg.row.refs.map f).sum)=_
    rw [← he,List.sum_ofFn,WithLp.toLp_sum]
    simp only [Function.comp_apply,f,WithLp.toLp_smul,scopeQ]
  unfold positionError rawPosition currentError formalCenter
  rw [WithLp.toLp_add,hC]
  abel

/-- Terminal correction cost uses the proved actual retained absolute
sum, without a positive-shift hypothesis at depth zero. -/
theorem position_error_rms (μ : Measure Ω) (P : Parameters A K s d)
    (live : Live A K s d n cfg) (hDepth : n+0+1=K/2) (states : Ω→State cfg)
    {Q : ℝ} (hQ : 0≤Q)
    (hCurrent : MemLp (fun ω => currentError P (states ω)) 2 μ)
    (hEach : ∀ j, MemLp (fun ω => scopeQ P (states ω) j) 2 μ ∧
      rms μ (fun ω => scopeQ P (states ω) j)≤Q) :
    MemLp (fun ω => positionError (states ω)) 2 μ ∧
    rms μ (fun ω => positionError (states ω)) ≤ rms μ (fun ω => currentError P (states ω))+
      ((Precision.q A K)^18)⁻¹*(cfg.row.radius*cfg.row.speed)*Q := by
  let β := fun j : Fin cfg.row.refs.length => (cfg.row.refs.get j).2
  let G := fun j ω => scopeQ P (states ω) j
  have he : (fun ω => positionError (states ω)) =
      (fun ω => currentError P (states ω))-(fun ω => ∑ j, β j • G j ω) :=
    funext (fun ω=>position_error_eq P (states ω))
  obtain ⟨hMem,hR⟩ := rms_weighted_sum_le μ β G (fun j => (hEach j).1)
  rw [he]
  refine ⟨hCurrent.sub hMem,(rms_sub_le μ hCurrent hMem).trans (add_le_add le_rfl (hR.trans ?_))⟩
  have hMass := live_retained_absolute_sum P.large P.grid P.dyadic P.cutoff live
    (by omega : n<K/2)
  calc
    _ ≤ ∑ j, |β j| * Q := Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (hEach j).2 (abs_nonneg _))
    _ = (∑ j, |β j|)*Q := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hMass hQ

def F (P : Parameters A K s d) : Space d→ℝ := scaledPotential P.prior.U (Precision.a A K)

def trueGrad (P : Parameters A K s d) (x : Vec d) : Vec d := (gradient (F P) (toLp 2 x)).ofLp

/-- Actual terminal gradient query versus actual canonical force.
Only the source second moments of the two centers are charged. -/
theorem terminal_bias_rms (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Parameters A K s d)
    (live : Live A K s d n cfg) (hDepth : n+0+1=K/2) (states : Ω→State cfg)
    (hMode : ∀ x, P.prior.U 0≤P.prior.U x)
    (hX : MemLp (fun ω => (states ω).comparison.1) 2 μ)
    (hY : MemLp (fun ω => rawPosition (states ω)) 2 μ) :
    MemLp (nodeError P 0 live hDepth (trueGrad P) states) 2 μ ∧
    rms μ (nodeError P 0 live hDepth (trueGrad P) states)≤
      (Precision.a A K)*rms μ (fun ω => positionError (states ω))+
        (Precision.a A K)*cfg.row.radius*
        (rms μ (fun ω => (states ω).comparison.1)+2*√(Module.finrank ℝ (Space d):ℝ)) := by
  let a := Precision.a A K
  have ha : 0<a := Precision.a_pos (by have h := P.grid; omega)
  let a₀ : NNReal := ⟨a,ha.le⟩
  let V := VisitCoefficients.fixed_parameters P.large P.grid P.dyadic P.cutoff
  have ha1 : a₀≤1 := by
    exact_mod_cast (pow_le_one₀ V.q_range.1.le (V.q_range.2.trans (by norm_num)) (n:=A))
  obtain ⟨hr,hr1,_,_,_,_,_,_⟩ := live_geometry live P.large P.grid P.dyadic P.cutoff
  have hκ : 0<P.prior.κ := by linarith [P.prior.kappa_ge]
  have hMap : ContDiff ℝ 1 (fun x : Space d => Real.sqrt a • x) :=
    contDiff_id.const_smul (Real.sqrt a)
  have hf : ContDiff ℝ 1 (F P) := P.prior.differentiable.comp hMap
  have hs : StrongConvexOn Set.univ (a*P.prior.κ⁻¹) (F P) :=
    scaled_strongConvexOn ha.le P.prior.stronglyConvex
  have hm : ∀ x, F P 0≤F P x := by
    intro x
    simpa only [F,scaledPotential,smul_zero] using hMode (Real.sqrt a • x)
  have hLip : LipschitzWith a₀ (gradient (F P)) :=
    lipschitz_scaled_gradient P.prior.differentiable.differentiable_one P.prior.gradientLip a₀
  let Q := fun ω => force P cfg (states ω).comparison
  have hL : LipschitzWith a₀ (P.prior.force A K cfg.row.radius) :=
    actual_meanForce_lipschitz P.prior.kappa_ge ha P.prior.differentiable P.prior.stronglyConvex
      P.prior.gradientLip P.prior.mode P.prior.mode_min cfg.row.radius hr hr1
  have hQ : AEStronglyMeasurable Q μ :=
    hL.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable
  have he : nodeError P 0 live hDepth (trueGrad P) states =
      fun ω => gradient (F P) (rawPosition (states ω))-Q ω := by
    funext ω
    rw [nodeError_terminal]
    simp only [trueGrad,rawPosition,WithLp.toLp_ofLp,Q]
  rw [he]
  exact terminal_force_rms μ hf ha1 (mul_pos ha (inv_pos.mpr hκ)) hr hr1 hs hm hLip
    (fun ω => (states ω).comparison.1) (fun ω => rawPosition (states ω)) Q hX hY hQ
    (Filter.Eventually.of_forall (fun _=>rfl))

/-- A terminal member of the actual coupled source traversal, retaining
its own controller state and exact terminal depth. -/
structure Leaf (P : Parameters A K s d) (Ω : Type*) where
  n : ℕ
  cfg : Config (s*A) d
  live : Live A K s d n cfg
  depth : n+0+1=K/2
  states : Ω→State cfg

variable {T : Type*} [Fintype T] [Nonempty T]

/-- Close the manuscript's maximum on literal actual gradient and
position errors. The remaining entry inputs are the already defined
cumulative creator Budgets and true source second moments. -/
theorem close_actual_terminal_maximum (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Parameters A K s d) (leaf : T→Leaf P Ω)
    (hMode : ∀ x, P.prior.U 0≤P.prior.U x)
    {CQ CF M : ℝ} (hCQ : 0≤CQ) (hCF : 0≤CF) (hM : 1≤M)
    (hCenter : ∀ t, MemLp (fun ω => ((leaf t).states ω).comparison.1) 2 μ ∧
      rms μ (fun ω => ((leaf t).states ω).comparison.1)+
        2*√(Module.finrank ℝ (Space d):ℝ) ≤ CF*M)
    (hForce : ∀ t j, MemLp (fun ω => scopeQ P ((leaf t).states ω) j) 2 μ ∧
      rms μ (fun ω => scopeQ P ((leaf t).states ω) j)≤CQ*M) :
    let q := Precision.q A K
    let b := fun t => (leaf t).cfg.row.radius*(leaf t).cfg.row.speed
    let Y := fun t => rms μ (fun ω => positionError ((leaf t).states ω))
    let F := fun t => rms μ (nodeError P 0 (leaf t).live (leaf t).depth (trueGrad P) (leaf t).states)
    let D := terminalMaximum b F
    let G := (K:ℝ)*(q^50)⁻¹+(q^18)⁻¹*CQ+2*CF
    (∀ t, Budget μ P (leaf t).n 0 (leaf t).states (D+1)) →
    D≤2*(Precision.a A K)*G*M ∧
    (∀ t, Y t≤b t*(2*G)*M) ∧
    (∀ t, F t≤b t*(2*G)*M) := by
  intro q b Y F D G hBudget
  let a := Precision.a A K
  let V := VisitCoefficients.fixed_parameters P.large P.grid P.dyadic P.cutoff
  obtain ⟨hq,hq2⟩ := V.q_range
  have ha : 0≤a := pow_nonneg hq.le _
  have ha1 : a≤1 := pow_le_one₀ hq.le (hq2.trans (by norm_num))
  have hA : (K:ℝ)*(q^50)⁻¹≤(q^51)⁻¹ := by
    refine (mul_le_mul_of_nonneg_right (schedule_depth_le_inverse_q (A:=A) P.grid (by have := P.large; omega))
      (show 0≤(q^50)⁻¹ by positivity)).trans_eq ?_
    rw [← mul_inv,← pow_succ']
  have hSmall := weighted_absorption_from_exponents hq hq2 (show a=q^A from rfl)
    (show 51+1≤A by have := P.large; omega) hA
  have hb (t : T) : 0<b t := by
    have hg := live_geometry (leaf t).live P.large P.grid P.dyadic P.cutoff
    exact mul_pos hg.1 (by linarith [hg.2.2.1])
  have hD : 0≤D := by
    obtain ⟨t⟩ : Nonempty T := inferInstance
    exact (div_nonneg (rms_nonneg _ _) (hb t).le).trans (terminalMaximum_ge b F t)
  have hY (t : T) :
      MemLp (fun ω => positionError ((leaf t).states ω)) 2 μ ∧
      Y t≤b t*(((K:ℝ)*(q^50)⁻¹)*(D+1)+(q^18)⁻¹*CQ*M) := by
    have hCur := (hBudget t).current
    obtain ⟨hm,hy⟩ := position_error_rms μ P (leaf t).live (leaf t).depth
      (leaf t).states (mul_nonneg hCQ (by linarith)) hCur.1 (hForce t)
    have hs := hCur.2
    change rms μ (fun ω => currentError P ((leaf t).states ω))≤
      b t*(((leaf t).n:ℝ)*(q^50)⁻¹*(D+1)) at hs
    have hn : ((leaf t).n:ℝ)≤K := by
      have ht := (leaf t).depth
      exact_mod_cast (show (leaf t).n≤K by omega)
    refine ⟨hm,hy.trans ?_⟩
    change rms μ (fun ω => currentError P ((leaf t).states ω))+
      (q^18)⁻¹*b t*(CQ*M)≤_
    have hs' : rms μ (fun ω => currentError P ((leaf t).states ω))≤
        b t*(((K:ℝ)*(q^50)⁻¹)*(D+1)) :=
      hs.trans (by
        have hb0 := (hb t).le
        have hD1 : 0≤D+1 := by linarith
        gcongr)
    exact (add_le_add hs' le_rfl).trans_eq (by ring)
  have hF (t : T) : F t≤a*Y t+a*b t*(2*CF)*M := by
    have hX := (hCenter t).1
    have hRaw : MemLp (fun ω => rawPosition ((leaf t).states ω)) 2 μ := by
      have hn := (hY t).1.add hX
      change MemLp (fun ω => positionError ((leaf t).states ω)+((leaf t).states ω).comparison.1) 2 μ at hn
      simpa only [positionError,sub_add_cancel] using hn
    have h := (terminal_bias_rms μ P (leaf t).live (leaf t).depth (leaf t).states hMode hX hRaw).2
    have hR : (leaf t).cfg.row.radius≤2*b t := by
      have hGeo := live_geometry (leaf t).live P.large P.grid P.dyadic P.cutoff
      dsimp only [b]
      nlinarith only [hGeo.1,hGeo.2.2.1]
    have hXb := (hCenter t).2
    change F t≤a*Y t+a*b t*(2*CF)*M
    refine h.trans (add_le_add le_rfl ?_)
    calc
      _ ≤ a*(2*b t)*(CF*M) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hR ha) hXb
          (add_nonneg (rms_nonneg _ _) (by positivity)) (by positivity [hb t])
      _ = _ := by ring
  exact weighted_terminal_absorption b F Y hb (fun _ => rms_nonneg _ _) ha ha1
    (by positivity) (by positivity) (by positivity) (by linarith) hM hSmall (fun t => (hY t).2) hF

end
end ColdStartV13.VisitActualTerminalMaximum

#print axioms ColdStartV13.VisitActualTerminalMaximum.position_error_rms
#print axioms ColdStartV13.VisitActualTerminalMaximum.terminal_bias_rms
#print axioms ColdStartV13.VisitActualTerminalMaximum.close_actual_terminal_maximum
