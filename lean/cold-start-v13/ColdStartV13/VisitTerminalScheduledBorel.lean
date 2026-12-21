import ColdStartV13.VisitTerminalSourceTable
import ColdStartV13.VisitTerminalPhysicalPath
import ColdStartV13.VisitTerminalBorelSource
namespace ColdStartV13.VisitTerminalScheduledBorel
open ColdStartV13.VisitTerminalSourceTable ColdStartV13.VisitTerminalBorelSource
open ColdStartV13.GibbsCurvature ColdStartV13.VisitPositionHessianRoot ColdStartV13.VisitCoefficientJointFramePrice
open ColdStartV13.V13PosteriorForce ColdStartV13.ForceMixing
open scoped Topology
open ColdStartV13.VisitTerminalSelectedTable
open ColdStartV13.VisitTerminalScheduled
open ColdStartV13.VisitCoefficientScheduledBank ColdStartV13.VisitTerminalNativeHessian
open ColdStartV13.KineticPhaseEntropyBudget ColdStartV13.TauCetiPort InformationTheory
open Finset Real Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientOmegaPrice
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitActualPathHessianPrice
open ColdStartV13.VisitActualPathPriceExternal ColdStartV13.ClockPathSpareRieszBank
open ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitMomentumRegression ColdStartV13.OuterTableColumns
open scoped ENNReal
open ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitPrecisionAverage
open ColdStartV13.ClockScheduledHstarPrice
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

variable {T : Type*} [MeasurableSpace T]
theorem scheduled_joint (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (K : Kernel T X) [IsMarkovKernel K] (x : T→X) (hx : Measurable x) (ζ : T→Reduction C.p C.H)
    (s p : T→ℝ) (hs : ∀r,s r∈Icc (0:ℝ) (1/16)) (hp : ∀r,10≤p r) (hm : Measurable p)
    (he : ∀i,Measurable (fun r=>retained C.p C.H (ζ r) (s r) i)) (j : C.Idx) :
    Measurable (fun r=>rowCost C t u (K r) (x r) (ζ r) (s r) (p r) j) := by
  let w := (C.w t u j).d
  let A' := fun r=>C.obs t u j (x r)
  let b := fun r=>gain (p r)
  let e := fun r=>full (b r) (retained C.p C.H (ζ r) (s r))
  have hB : Measurable b := by unfold b gain;fun_prop
  have hb0 (r : T) : 0<b r := by have := hp r;unfold b gain;apply Real.sqrt_pos.mpr;positivity
  have hsq (r : T) : (b r)^2=p r/(1+p r) := Real.sq_sqrt (by have := hp r;positivity)
  have hβ (r : T) : (b r)^2<1 := by rw [hsq,div_lt_iff₀ (by have := hp r;linarith)];linarith
  have hlen (r : T) : mass (e r)=(b r)^2 := by
    apply fixed_norm
    calc
      _ ≤ (s r)^2*2 := retained_mass C.p1 (ζ r) (s r)
      _ ≤ 1/2 := by nlinarith [(hs r).1,(hs r).2,mul_nonneg (hs r).1 (sub_nonneg.mpr (hs r).2)]
      _ ≤ _ := VisitTerminalPhysicalPath.bound (hp r)
  have hE (i) : Measurable (fun r=>e r i) := by
    induction i using Fin.lastCases with
    | cast i => simpa only [e,full,Fin.lastCases_castSucc] using he i
    | last =>
      simp only [e,full,Fin.lastCases_last]
      exact (hB.pow_const 2 |>.sub (Finset.measurable_sum _ (fun i _=>(he i).pow_const 2))).sqrt
  let V := pathPotential C.U C.a w
  let hW := (path_potential_regular C.hk C.pars.1 (C.gain ht u j) C.hU C.hsc C.hlip C.x₀ C.hmode).1
  let B := fun r=>pathFrame C.U C.a w hW (x r) (A' r)
  let : MeasurableSpace (X→L[ℝ]X) := borel _
  let : BorelSpace (X→L[ℝ]X) := ⟨rfl⟩
  have hPSD (y v : X) : 0≤fderiv ℝ (fderiv ℝ V) y v v :=
    ((path_potential_regular C.hk C.pars.1 (C.gain ht u j) C.hU C.hsc C.hlip C.x₀ C.hmode).2.1 y v).1
  have hBank (r : T) (A : C.Y) (v : X) :
      smoothHessian (gibbs (scaledPotential C.U C.a)) (pathRadius w) (pathRead (x r) w (A' r) A) v v=‖B r A v‖^2 := by
    have h := hessianRoot_inner V hW hPSD (pathRead (x r) w (A' r) A) v v
    rw [hessianRoot_adjoint,real_inner_self_eq_norm_sq] at h
    exact h.symm
  have hk : Measurable (fun z : T×ArraySpace (Total C.p C.H+1) d=>keep z.2) := keep.continuous.measurable.comp measurable_snd
  have hx' : Measurable (fun z : T×ArraySpace (Total C.p C.H+1) d=>x z.1) := hx.comp measurable_fst
  have hA' (i : Fin (C.w t u j).size) : Measurable (fun z : T×ArraySpace (Total C.p C.H+1) d=>A' z.1 (keep z.2) i) :=
    (render_continuous C.frame (reads C.p C.H d) C.p1 _).measurable.comp (hx'.prodMk hk)
  have hB' : Measurable (fun z : T×ArraySpace (Total C.p C.H+1) d=>B z.1 (keep z.2)) :=
    (hessianRoot_continuous V hW hPSD).measurable.comp
      (hx'.add (Finset.measurable_sum _ (fun i _=>(hA' i).const_smul (w i))))
  have h := frame_cost K b hB hb0 hβ e hE hlen _ hB'
  convert h using 1
  funext r
  apply lintegral_congr
  intro y
  unfold rowPrice
  rw [physical_vector C.p1 (ζ r) (hs r) (hp r)]
  exact Finset.sum_congr rfl (fun i _=>congrArg ENNReal.ofReal (hBank r (keep y) _))


theorem scheduled (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (K : Kernel T X) [IsMarkovKernel K] (x : X) (ζ : T→Reduction C.p C.H)
    (s p : T→ℝ) (hs : ∀r,s r∈Icc (0:ℝ) (1/16)) (hp : ∀r,10≤p r) (hm : Measurable p)
    (he : ∀i,Measurable (fun r=>retained C.p C.H (ζ r) (s r) i)) (j : C.Idx) :
    Measurable (fun r=>rowCost C t u (K r) x (ζ r) (s r) (p r) j) :=
  scheduled_joint C ht u K (fun _=>x) measurable_const ζ s p hs hp hm he j

end
end ColdStartV13.VisitTerminalScheduledBorel
#print axioms ColdStartV13.VisitTerminalScheduledBorel.scheduled_joint
#print axioms ColdStartV13.VisitTerminalScheduledBorel.scheduled
