import ColdStartV13.VisitGaussianOffTreeTapePull

namespace ColdStartV13.VisitGaussianOffTreeSubTape
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareSupport ColdStartV13.VisitGaussianOffTreeFiniteReplay
open ColdStartV13.VisitGaussianOffTreeAuxRequests ColdStartV13.VisitGaussianOffTreeTapePull
open ColdStartV13.VisitGaussianOffTreeReferenceMass
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "γ" => stdGaussian E

private theorem ref_list (C : Data d) (k : ℕ) (cfg cfg' : Config C.p d) (j : Ref cfg)
    (h : referCfg cfg (rowAt cfg j).1=some cfg') :
    refList C k cfg j = nativeSupport C k cfg' := by
  simp only [refList,h,Option.map_some,Option.getD_some]
  rfl

private def refIndex (C : Data d) (k : ℕ) (cfg cfg' : Config C.p d) (j : Ref cfg)
    (h : referCfg cfg (rowAt cfg j).1=some cfg') :
    KR C k cfg j ≃ Slot C k cfg' :=
  Equiv.cast (congrArg (Fin ∘ List.length) (ref_list C k cfg cfg' j h))

private theorem get_equiv {A : Type*} {a b : List A} (h : a=b) (i : Fin b.length) :
    a.get ((Equiv.cast (congrArg (Fin ∘ List.length) h)).symm i)=b.get i := by
  subst b
  rfl

/-- Same reference tape with the address equality cast from the
original grouped list to the referenced call's own native slot list. -/
def refRead (C : Data d) (k : ℕ) (cfg cfg' : Config C.p d) (j : Ref cfg)
    (h : referCfg cfg (rowAt cfg j).1=some cfg') (z : KR C k cfg j→E) : Slot C k cfg'→E :=
  z ∘ (refIndex C k cfg cfg' j h).symm

theorem ref_measure (C : Data d) (k : ℕ) (cfg cfg' : Config C.p d) (j : Ref cfg)
    (h : referCfg cfg (rowAt cfg j).1=some cfg') :
    MeasurePreserving (refRead C k cfg cfg' j h)
      (Measure.pi fun _ : KR C k cfg j=>γ) (Measure.pi fun _ : Slot C k cfg'=>γ) :=
  by
    let e := refIndex C k cfg cfg' j h
    let P := MeasurableEquiv.piCongrLeft (fun _ : Slot C k cfg'=>E) e
    have he : (P : (KR C k cfg j→E)→(Slot C k cfg'→E))=refRead C k cfg cfg' j h := by
      funext z i
      have H := MeasurableEquiv.piCongrLeft_apply_apply e
        (β:=fun _ : Slot C k cfg'=>E) z (e.symm i)
      rw [e.apply_symm_apply] at H
      exact H
    rw [←he]
    exact measurePreserving_piCongrLeft (fun _ : Slot C k cfg'=>γ) e

theorem ref_project (C : Data d) (k : ℕ) (cfg cfg' : Config C.p d) (j : Ref cfg)
    (h : referCfg cfg (rowAt cfg j).1=some cfg') (task : cfg.task=.auxiliary) (n : Noise C.p d) :
    refRead C k cfg cfg' j h ((splitTape C k cfg task (project C (k+1) cfg n)).1.1.1 j) =
      project C k cfg' n := by
  funext i
  let e := refIndex C k cfg cfg' j h
  calc
    _ = toLp 2 (n ((refList C k cfg j).get (e.symm i)).1 ((refList C k cfg j).get (e.symm i)).2) :=
      read_project C k cfg task n (.inl (some (some j))) (e.symm i)
    _ = _ := by
      have he : (refList C k cfg j).get (e.symm i)=(nativeSupport C k cfg').get i :=
        get_equiv (ref_list C k cfg cfg' j h) i
      exact congrArg (fun a : List (Edge C.p)×NoiseRole=>(toLp 2 (n a.1 a.2) : E)) he

theorem out_project (C : Data d) (k : ℕ) (cfg : Config C.p d) (i : Clock C.p)
    (task : cfg.task=.auxiliary) (n : Noise C.p d) :
    (splitTape C k cfg task (project C (k+1) cfg n)).2 i =
      project C k (outputCfg cfg (gridRows C.q C.L cfg 0 0) i) n := by
  funext j
  exact read_project C k cfg task n (.inr i) j

theorem current_project (C : Data d) (k : ℕ) (cfg : Config C.p d)
    (task : cfg.task=.auxiliary) (n : Noise C.p d) :
    (splitTape C k cfg task (project C (k+1) cfg n)).1.1.2=toLp 2 (n cfg.path .shift) ∧
    (splitTape C k cfg task (project C (k+1) cfg n)).1.2=toLp 2 (n cfg.path .auxiliary) := by
  exact ⟨read_project C k cfg task n (.inl (some none)) (),
    read_project C k cfg task n (.inl none) ()⟩

end
end ColdStartV13.VisitGaussianOffTreeSubTape
#print axioms ColdStartV13.VisitGaussianOffTreeSubTape.ref_project
#print axioms ColdStartV13.VisitGaussianOffTreeSubTape.out_project
