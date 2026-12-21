import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectPositiveJointRows
import ColdStartV13.V0808DirectPositiveClockForce
import ColdStartV13.VisitTerminalCharts

/-! The actual t-continuous initial direct error uses the same raw
root and normalized momentum before the physical chart. Its two
vector fields are the existing literal h_Z and Delta, not chosen
conditional versions. -/
namespace ColdStartV13.V0808DirectPhysicalBorel
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.V0808DirectPhysicalRows (lag gaussian tape)
open ColdStartV13.V0808DirectPositiveJointRows (gaussian_cont tape_cont)
open ColdStartV13.V0808DirectPositiveClockJac (root root_smooth)
open ColdStartV13.V0808DirectPositiveClockForce (delta_cont)
open ColdStartV13.VisitInitialLagMarkedEnergy (mark)
open ColdStartV13.VisitTerminalCharts (clip clip_mem clip_eq)
open scoped RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
abbrev TestParam (d : ℕ) := ℝ×((ℝ×Space d)×(Space d×Space d))
local notation "A" => TestParam d
local notation "I" => Icc (0:ℝ) (1/2)
local notation "S" => (Set.prod I (univ : Set ((ℝ×X)×(X×X))))

def clipClock (t : ℝ) := clip (1/2) t
theorem clipClock_mem (t : ℝ) : clipClock t∈I := clip_mem (by norm_num) _
theorem clipClock_eq {t : ℝ} (ht : t∈I) : clipClock t=t := clip_eq ht
theorem clipClock_continuous : Continuous clipClock := continuous_const.max (continuous_id.min continuous_const)

def core (q : A) : ℝ×(X×X) := (q.1,(q.2.1.2,q.2.2.1))
def centre (C : Data d) (q : A) : X := q.2.1.2+q.1 • root C (core q)
def hZ (C : Data d) (q : A) : X := lag C q.1 q.2.1.2 q.2.1.1 q.2.2.1 q.2.2.2
def Δ (C : Data d) (q : A) : X := mark C.frame q.1 q.2.1.2 q.2.2.1 .delta
def perturbation (C : Data d) (q : A) : X := q.1 • Δ C q + hZ C q

theorem core_cont : Continuous (core (d:=d)) :=
  continuous_fst.prodMk ((continuous_snd.comp continuous_snd.fst).prodMk continuous_snd.snd.fst)

theorem centre_cont (C : Data d) : Continuous (centre C) :=
  continuous_snd.fst.snd.add (continuous_fst.smul ((root_smooth C).continuous.comp core_cont))

def lagRows (C : Data d) (q : A) (i : Fin d) : ℝ :=
  gaussian C q.1 q.2.1.2 q.2.2.1 (true,i)+
    q.2.1.1*inner ℝ q.2.2.2
      (tape C q.1 q.2.1.2 q.2.2.1 (true,i))

theorem lagRows_cont (C : Data d) (i : Fin d) :
    ContinuousOn (fun q : A=>lagRows C q i) S := by
  have hm : MapsTo (core (d:=d)) S (Set.prod I (univ : Set (X×X))) := fun q hq=>⟨hq.1,mem_univ _⟩
  have hs : Continuous (fun q : A=>q.2.1.1) := continuous_snd.fst.fst
  have hz : Continuous (fun q : A=>q.2.2.2) := continuous_snd.snd.snd
  have hG := (gaussian_cont C i).comp core_cont.continuousOn hm
  have hW := (tape_cont C i).comp core_cont.continuousOn hm
  have h : ContinuousOn (fun q : A=>
      gaussian C q.1 q.2.1.2 q.2.2.1 (true,i)+
        q.2.1.1*inner ℝ q.2.2.2
          (tape C q.1 q.2.1.2 q.2.2.1 (true,i))) S :=
    hG.add (hs.continuousOn.mul (hz.continuousOn.inner hW))
  exact h

theorem hZ_cont (C : Data d) : ContinuousOn (hZ C) S := by
  have hP : ContinuousOn (lagRows C) S := continuousOn_pi.mpr (lagRows_cont C)
  have hL : Continuous (WithLp.toLp 2 : (Fin d→ℝ)→X) :=
    PiLp.continuous_toLp 2 (fun _ : Fin d=>ℝ)
  have he : hZ C=(WithLp.toLp 2 : (Fin d→ℝ)→X) ∘ lagRows C := rfl
  rw [he]
  exact hL.comp_continuousOn hP

def clipped (q : A) : A := (clipClock q.1,q.2)

theorem clipped_eq (q : A) (hq : q.1∈I) : clipped q=q := by
  exact Prod.ext (clipClock_eq hq) rfl

theorem clipped_cont : Continuous (clipped (d:=d)) :=
  (clipClock_continuous.comp continuous_fst).prodMk continuous_snd

theorem lag_clipped_meas (C : Data d) : Measurable (hZ C ∘ clipped) := by
  have hMap : MapsTo (clipped (d:=d)) univ S := fun q _=>⟨clipClock_mem q.1,mem_univ _⟩
  have h : ContinuousOn (hZ C ∘ clipped) univ := (hZ_cont C).comp clipped_cont.continuousOn hMap
  exact (continuousOn_univ.mp h).measurable

theorem delta_clipped_meas (C : Data d) : Measurable (Δ C ∘ clipped) := by
  let Q : A→ℝ×(X×X) := core ∘ clipped
  let D : ℝ×(X×X)→X := fun a=>mark C.frame a.1 a.2.1 a.2.2 .delta
  have hQ : Continuous Q := core_cont.comp clipped_cont
  have hMap : MapsTo Q univ (Set.prod I (univ : Set (X×X))) :=
    fun q _=>⟨clipClock_mem q.1,mem_univ _⟩
  have hD : ContinuousOn D (Set.prod I (univ : Set (X×X))) := delta_cont C
  have h : ContinuousOn (D ∘ Q) univ := hD.comp hQ.continuousOn hMap
  exact (continuousOn_univ.mp h).measurable

theorem perturbation_meas (C : Data d) : Measurable (perturbation C ∘ clipped) := by
  let u : A→ℝ := fun a=>clipClock a.1
  let D : A→X := Δ C ∘ clipped
  let Z : A→X := hZ C ∘ clipped
  have hu : Measurable u := clipClock_continuous.measurable.comp measurable_fst
  have hD : Measurable D := delta_clipped_meas C
  have hZ' : Measurable Z := lag_clipped_meas C
  have he : perturbation C ∘ clipped=fun a=>u a • D a+Z a := rfl
  rw [he]
  exact (hu.smul hD).add hZ'

#print axioms centre_cont
#print axioms hZ_cont
#print axioms perturbation_meas
end
end ColdStartV13.V0808DirectPhysicalBorel

#assert_standard_axioms ColdStartV13.V0808DirectPhysicalBorel.perturbation_meas
#assert_standard_axioms ColdStartV13.V0808DirectPhysicalBorel.lag_clipped_meas
#assert_standard_axioms ColdStartV13.V0808DirectPhysicalBorel.delta_clipped_meas
