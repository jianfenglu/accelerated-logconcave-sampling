import ColdStartV13.VisitGaussianOffTreeAuxCache
import ColdStartV13.VisitGaussianOffTreeAuxRequests
import ColdStartV13.VisitGaussianOffTreeAuxProduct

namespace ColdStartV13.VisitGaussianOffTreeTapePull
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeLive ColdStartV13.VisitGaussianOffTreeCompareSupport
open ColdStartV13.VisitGaussianOffTreeFiniteReplay ColdStartV13.VisitGaussianOffTreeReferenceMass
open ColdStartV13.VisitGaussianOffTreeAuxRequests ColdStartV13.VisitGaussianOffTreeAuxProduct
open ColdStartV13.VisitGaussianSupply
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "γ" => stdGaussian E

private theorem noncached {p : ℕ} (cs : List (Config p d))
    (a : List (Edge p) × NoiseRole) (ha : a∈VisitNoisePathTrace.requests cs) :
    a.2≠.physical := by
  obtain ⟨r,_,hr⟩:=List.mem_flatMap.mp ha
  obtain ⟨role,hRole,rfl⟩:=List.mem_map.mp hr
  by_cases h:r.task=.auxiliary
  · have h' : role=.auxiliary ∨ role=.shift := by simpa [VisitNoisePathTrace.requestRoles,h] using hRole
    rcases h' with rfl | rfl
    · change NoiseRole.auxiliary≠.physical
      intro e
      cases e
    · change NoiseRole.shift≠.physical
      intro e
      cases e
  · have h' : role=.shift := by simpa [VisitNoisePathTrace.requestRoles,h] using hRole
    subst role
    change NoiseRole.shift≠.physical
    intro e
    cases e
  
/-- Reprojecting an inflated private tape recovers it exactly.
Injectivity of the real native request list, and absence of the
already revealed cache role, both matter. -/
theorem project_inflate (C : Data d) (k : ℕ) (cfg : Config C.p d)
    (hN : (nativeSupport C k cfg).Nodup)
    (cache : List (Edge C.p)→Vec d) (z : Slot C k cfg→E) :
    project C k cfg (inflate C k cfg cache z)=z := by
  classical
  funext j
  let a := (nativeSupport C k cfg).get j
  have ha : a∈nativeSupport C k cfg:=List.get_mem _ _
  have hR:a.2≠.physical:=noncached _ _ ha
  have he := hN.injective_get (Classical.choose_spec (List.mem_iff_get.mp ha))
  change (toLp 2 (inflate C k cfg cache z a.1 a.2) : E)=z j
  simp only [inflate,hR,ite_false,dite_eq_left ha,he]

/-- Each exact labeled slot is read as a single projection of the
parent private tape. No lookup in a separately sampled subcylinder. -/
def read (C : Data d) (k : ℕ) (cfg : Config C.p d)
    (task : cfg.task=.auxiliary) (z : Slot C (k+1) cfg→E)
    (j : Kind (Ref cfg) (Clock C.p))
    (a : Label (KR C k cfg) (KO C k cfg) j) : E :=
  z (Classical.choose (List.mem_iff_get.mp (show tag C k cfg j a∈nativeSupport C (k+1) cfg from
    mem_fixed C k cfg task j a)))

theorem read_project (C : Data d) (k : ℕ) (cfg : Config C.p d)
    (task : cfg.task=.auxiliary) (n : Noise C.p d)
    (j : Kind (Ref cfg) (Clock C.p)) (a : Label (KR C k cfg) (KO C k cfg) j) :
    read C k cfg task (project C (k+1) cfg n) j a =
      toLp 2 (n (tag C k cfg j a).1 (tag C k cfg j a).2) := by
  dsimp only [read,project]
  rw [Classical.choose_spec (List.mem_iff_get.mp (show tag C k cfg j a∈nativeSupport C (k+1) cfg from
    mem_fixed C k cfg task j a))]

def splitTape (C : Data d) (k : ℕ) (cfg : Config C.p d) (task : cfg.task=.auxiliary)
    (z : Slot C (k+1) cfg→E) :
    ((((j:Ref cfg)→KR C k cfg j→E)×E)×E)×((j:Clock C.p)→KO C k cfg j→E) :=
  ((((fun j a=>read C k cfg task z (.inl (some (some j))) a),
       read C k cfg task z (.inl (some none)) ()),read C k cfg task z (.inl none) ()),
    (fun j a=>read C k cfg task z (.inr j) a))

theorem split_measurable (C : Data d) (k : ℕ) (cfg : Config C.p d) (task : cfg.task=.auxiliary) :
    Measurable (splitTape C k cfg task) := by
  have he (j : Kind (Ref cfg) (Clock C.p)) (a : Label (KR C k cfg) (KO C k cfg) j) :
      Measurable (fun z=>read C k cfg task z j a) := measurable_pi_apply _
  exact (((measurable_pi_iff.mpr fun j=>measurable_pi_iff.mpr
      fun a=>he (.inl (some (some j))) a).prodMk (he (.inl (some none)) ())).prodMk
        (he (.inl none) ())).prodMk
      (measurable_pi_iff.mpr fun j=>measurable_pi_iff.mpr fun a=>he (.inr j) a)

private theorem parent_law (C : Data d) (t : ℕ) {b k : ℕ} {cfg : Config C.p d}
    (h : Ready C b k cfg) :
    HasLaw (fun ω=>project C k cfg ((source ω).step C.p t).fresh)
      (Measure.pi (fun _ : Slot C k cfg=>γ)) (baseMeasure d) := by
  let I := Slot C k cfg
  let request := fun (_:Unit) (j:I)=>(nativeSupport C k cfg).get j
  have hr : Function.Injective (fun x : Σ _ : Unit,I=>request x.1 x.2) := by
    rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩ he
    have hd : (nativeSupport C k cfg).Nodup :=
      requests_nodup C h (fun _=>0) (fun _ _=>0)
    have e : i=j := hd.injective_get he
    exact congrArg (fun i : I=>(⟨(),i⟩ : Σ _ : Unit,I)) e
  have H := VisitGaussianOffTreeNativeCylinder.physical (d:=d) t request hr
  exact (measurePreserving_funUnique (Measure.pi fun _ : I=>γ) Unit).hasLaw.comp H

/-- Splitting the actual parent tape has precisely the product law
used by the auxiliary successor. This is the same finite underlying
source realization, not an independent product newly chosen. -/
theorem split_law (C : Data d) (t : ℕ) {b k : ℕ} {cfg : Config C.p d}
    (h : Ready C b (k+1) cfg) (task : cfg.task=.auxiliary) :
    let PR := Measure.pi (fun j : Ref cfg=>Measure.pi (fun _ : KR C k cfg j=>γ))
    let PO := Measure.pi (fun j : Clock C.p=>Measure.pi (fun _ : KO C k cfg j=>γ))
    (Measure.pi (fun _ : Slot C (k+1) cfg=>γ)).map (splitTape C k cfg task) =
      (((PR.prod γ).prod γ).prod PO) := by
  intro PR PO
  have H := parent_law C t h
  have J := VisitGaussianOffTreeAuxProduct.physical (d:=d) t (tag C k cfg) (VisitGaussianOffTreeAuxRequests.injective C h task)
  have hMap : AEMeasurable (splitTape C k cfg task)
      ((baseMeasure d).map (fun w=>project C (k+1) cfg ((source w).step C.p t).fresh)) :=
    (split_measurable C k cfg task).aemeasurable
  rw [←H.map_eq,AEMeasurable.map_map_of_aemeasurable hMap H.aemeasurable]
  let fresh := fun (w : Realization d) (j : Kind (Ref cfg) (Clock C.p))
      (a : Label (KR C k cfg) (KO C k cfg) j) =>
    toLp 2 (((source w).step C.p t).fresh (tag C k cfg j a).1 (tag C k cfg j a).2)
  have hFlat : (fun w : Realization d => splitTape C k cfg task
      (project C (k+1) cfg ((source w).step C.p t).fresh)) =
      (fun w => ((((fun j a=>fresh w (.inl (some (some j))) a),fresh w (.inl (some none)) ()),
        fresh w (.inl none) ()),fun j a=>fresh w (.inr j) a)) := by
    funext w
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_
    · funext j a
      exact read_project C k cfg task ((source w).step C.p t).fresh (.inl (some (some j))) a
    · exact read_project C k cfg task ((source w).step C.p t).fresh (.inl (some none)) ()
    · exact read_project C k cfg task ((source w).step C.p t).fresh (.inl none) ()
    · funext j a
      exact read_project C k cfg task ((source w).step C.p t).fresh (.inr j) a
  unfold Function.comp
  rw [hFlat]
  exact J.map_eq

end
end ColdStartV13.VisitGaussianOffTreeTapePull
#print axioms ColdStartV13.VisitGaussianOffTreeTapePull.project_inflate
#print axioms ColdStartV13.VisitGaussianOffTreeTapePull.split_law
