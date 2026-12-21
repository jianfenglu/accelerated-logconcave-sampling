import ColdStartV13.VisitFinalPhysicalTapeSplice
import ColdStartV13.VisitArrayConditioning

namespace ColdStartV13.VisitFinalPhysicalReadSplice
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitFinalPhysicalTapeSplice
open ColdStartV13.VisitController
noncomputable section
variable {d p : ℕ}
local notation "Ω" => Realization d
local notation "X" => Space d

/-- Independent source copies for fixed physical impulse tape, original
position Gaussian, and original momentum refresh Gaussian, respectively.
The combined physical tape still has the same original joint law. -/
def join (w : (Ω×Ω)×Ω) : Ω :=
  splice refreshes (splice positions w.1,w.2)

theorem measurable_join (d : ℕ) : Measurable (join (d:=d)) :=
  (measurable_splice refreshes).comp
    (((measurable_splice positions).comp measurable_fst).prodMk measurable_snd)

theorem join_law (d : ℕ) :
    (((baseMeasure d).prod (baseMeasure d)).prod (baseMeasure d)).map join=baseMeasure d := by
  let μ := baseMeasure d
  let S : (Realization d×Realization d)×Realization d→Realization d×Realization d :=
    Prod.map (splice positions) id
  have hS : Measurable S := (measurable_splice positions).prodMap measurable_id
  have hs : ((μ.prod μ).prod μ).map S=μ.prod μ := by
    rw [←Measure.map_prod_map _ _ (measurable_splice positions) measurable_id,law,Measure.map_id]
  change ((μ.prod μ).prod μ).map (splice refreshes ∘ S)=μ
  rw [←Measure.map_map (measurable_splice refreshes) hS,hs,law]

theorem joined_length (w : (Ω×Ω)×Ω) (j : ℕ) (i : Fin 2) :
    readScalar (join w) j i=readScalar w.1.1 j i := rfl

theorem joined_base (w : (Ω×Ω)×Ω) (j k : ℕ) :
    readVector (join w) (VectorTag.physicalBase (p:=p) j k)=readVector w.1.1 (VectorTag.physicalBase (p:=p) j k) := rfl

theorem joined_visit (w : (Ω×Ω)×Ω) (j : ℕ) (a : List (Edge p)) (r : NoiseRole) :
    readVector (join w) (.physicalVisit j a r)=readVector w.1.1 (.physicalVisit j a r) := rfl

theorem joined_position (w : (Ω×Ω)×Ω) (j : ℕ) :
    readVector (join w) (VectorTag.position (p:=p) j)=readVector w.1.2 (VectorTag.position (p:=p) j) := rfl

theorem joined_refresh (w : (Ω×Ω)×Ω) (j : ℕ) :
    readVector (join w) (VectorTag.refresh (p:=p) j)=readVector w.2 (VectorTag.refresh (p:=p) j) := rfl

def noiseRead (j : ℕ) (w : (Ω×Ω)×Ω) : Ω×(X×X) :=
  (w.1.1,(toLp 2 (readVector w.1.2 (VectorTag.position (p:=p) j)),
    toLp 2 (readVector w.2 (VectorTag.refresh (p:=p) j))))

private theorem vectorMeas (tag : VectorTag p) :
    Measurable (fun w : Ω=>(toLp 2 (readVector w tag) : X)) :=
  (WithLp.measurable_toLp 2 (Vec d)).comp
    (measurable_pi_iff.mpr fun _=>measurable_pi_apply _)

theorem noiseRead_measurable (j : ℕ) : Measurable (noiseRead (p:=p) (d:=d) j) :=
  (measurable_fst.comp measurable_fst).prodMk
    (((vectorMeas (.position j : VectorTag p)).comp (measurable_snd.comp measurable_fst)).prodMk
      ((vectorMeas (.refresh j : VectorTag p)).comp measurable_snd))

theorem noiseRead_law (j : ℕ) :
    (((baseMeasure d).prod (baseMeasure d)).prod (baseMeasure d)).map (noiseRead (p:=p) j) =
      (baseMeasure d).prod ((stdGaussian X).prod (stdGaussian X)) := by
  let μ := baseMeasure d
  let P := fun w : Ω=>toLp 2 (readVector w (VectorTag.position (p:=p) j))
  let R := fun w : Ω=>toLp 2 (readVector w (VectorTag.refresh (p:=p) j))
  have hp := vector_standard_withLp (d:=d) (VectorTag.position (p:=p) j)
  have hr := vector_standard_withLp (d:=d) (VectorTag.refresh (p:=p) j)
  have hP : Measurable P := vectorMeas (.position j)
  have hR : Measurable R := vectorMeas (.refresh j)
  let S : (Ω×Ω)×Ω ≃ᵐ Ω×(Ω×Ω) := MeasurableEquiv.prodAssoc
  have hS : ((μ.prod μ).prod μ).map S=μ.prod (μ.prod μ) := Measure.prodAssoc_prod
  change ((μ.prod μ).prod μ).map (Prod.map id (Prod.map P R) ∘ S) = _
  rw [←Measure.map_map (measurable_id.prodMap (hP.prodMap hR)) S.measurable,hS,
    ←Measure.map_prod_map _ _ measurable_id (hP.prodMap hR),
    ←Measure.map_prod_map _ _ hP hR,Measure.map_id,hp.map_eq,hr.map_eq]

end
end ColdStartV13.VisitFinalPhysicalReadSplice
#print axioms ColdStartV13.VisitFinalPhysicalReadSplice.join_law
#print axioms ColdStartV13.VisitFinalPhysicalReadSplice.noiseRead_measurable
#print axioms ColdStartV13.VisitFinalPhysicalReadSplice.noiseRead_law
