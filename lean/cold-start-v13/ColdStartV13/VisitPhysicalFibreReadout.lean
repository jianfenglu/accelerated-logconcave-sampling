import ColdStartV13.VisitDriverMeasurableCore
import ColdStartV13.KineticLengthHistoryLaw
import ColdStartV13.ModeratePhysicalReadout

/-! The literal physical execution, split into the scalar length, fixed-length
pre-output impulse, and fresh position/refresh noises. This does not assert
that the impulse is close to any analytic comparison. -/
namespace ColdStartV13.VisitPhysicalFibreReadout
open MeasureTheory ProbabilityTheory WithLp Real
open ColdStartV13.VisitController ColdStartV13.VisitControllerMeasurable
open ColdStartV13.VisitDriverMeasurable ColdStartV13.VisitDriverReadout
open ColdStartV13.VisitDriverTape ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitProjectionWeights ColdStartV13.VisitProjectionCache
open ColdStartV13.VisitScheduledDriver ColdStartV13.VisitFullArithmeticCore
open ColdStartV13.ModeratePhysicalReadout ColdStartV13.ModeratePhysicalTV
open ColdStartV13.KineticLengthHistoryLaw ColdStartV13.RandomLengthDisintegration
open scoped ProbabilityTheory
noncomputable section
variable {p d : ℕ}

abbrev Phase (d : ℕ) := Space d×Space d

def stepLength (j : ℕ) (ω : Realization d) : ℝ :=
  sampleLength (1/16) (readScalar ω j 0) (readScalar ω j 1)

def fixedImpulse (q L : ℝ) (k : ℕ) (g : Vec d→Vec d) (j : ℕ)
    (w : Phase d) (z : ℝ×Realization d) : Space d :=
  let f := physicalFrame (k+1) ((source z.2).step p j)
  let ws := physicalWeights p (k+1)
  let C := cacheFromProjected ws
    (conditionalArray w.2.ofLp (projectionDirection z.1 (ws.map Prod.snd)) f.base)
  let F := (physicalTraverse q L k w.1.ofLp C.1 g (cacheNoise C.2 f.fresh)).value
  w.2-(z.1/2) • toLp 2 F

def positionRead (p j : ℕ) (ω : Realization d) : Space d :=
  toLp 2 (readVector ω (.position (p:=p) j))

def refreshRead (p j : ℕ) (ω : Realization d) : Space d :=
  toLp 2 (readVector ω (.refresh (p:=p) j))

def fixedRead (q L ξ : ℝ) (k : ℕ) (g : Vec d→Vec d) (j : ℕ)
    (w : Phase d) (z : ℝ×Realization d) : Phase d :=
  let W := fixedImpulse (p:=p) q L k g j w z
  (w.1+(z.1/2) • (W+positionRead p j z.2),
    (√(1+ξ))⁻¹ • (W+√ξ • refreshRead p j z.2))

theorem stepLength_measurable (j : ℕ) : Measurable (stepLength (d:=d) j) := by
  have h₁ := readScalar_measurable (d:=d) j 0
  have h₂ := readScalar_measurable (d:=d) j 1
  unfold stepLength sampleLength
  fun_prop

theorem stepLength_law (j : ℕ) : (baseMeasure d).map (stepLength j)=lengthScalarLaw := by
  let c : Realization d→ℝ×ℝ := fun ω => (readScalar ω j 0,readScalar ω j 1)
  have hc : Measurable c :=
    (readScalar_measurable j 0).prodMk (readScalar_measurable j 1)
  have hl : Measurable (fun z : ℝ×ℝ => sampleLength (1/16) z.1 z.2) := by
    unfold sampleLength
    fun_prop
  have he : (baseMeasure d).map c=lengthPairLaw := by
    unfold c readScalar baseMeasure lengthPairLaw
    exact Measure.infinitePi_map_eval_prod (show
      (Sum.inl (j,(0:Fin 2)) : Address d) ≠ Sum.inl (j,1) by simp)
  change Measure.map ((fun z : ℝ×ℝ => sampleLength (1/16) z.1 z.2) ∘ c) _=_
  rw [← Measure.map_map hl hc,he]
  rfl

theorem fixedImpulse_measurable (q L : ℝ) (k : ℕ) {g : Vec d→Vec d}
    (hg : Measurable g) (j : ℕ) (w : Phase d) :
    Measurable (fixedImpulse (p:=p) q L k g j w) := by
  let B := ℝ×Realization d
  let f (z : B) := physicalFrame (k+1) ((source z.2).step p j)
  let ws := physicalWeights p (k+1)
  let bs := (physicalBaseRows p d j (ws.length+2)).map fun r => r ∘ (Prod.snd (α:=ℝ))
  have hB : Rows bs := (physicalBaseRows_measurable p d j _).comp measurable_snd
  have hBe (z : B) : (f z).base=bs.map fun r => r z := by
    simpa [f,bs,ws,List.map_map,Function.comp_def] using physicalBaseRows_eval p d j k z.2
  let P (_ : B) := w.2.ofLp
  let es := directionRows (Prod.fst (α:=ℝ) (β:=Realization d)) (ws.map Prod.snd)
  let ys := conditionedRows P es bs
  have hys : Rows ys := conditionedRows_measurable measurable_const
    (directionRows_measurable measurable_fst _) hB
  let Z (z : B) := (ys.map fun r => r z).headD 0
  have hZ : Measurable Z := hys.head _
  let cache (z : B) : Cache p d := (ws.map Prod.fst).zip (ys.tail.map fun r => r z)
  have hf (a : List (Edge p)) (r : NoiseRole) :
      Measurable (fun z : B => (f z).fresh a r) :=
    (readVector_measurable (.physicalVisit j a r)).comp measurable_snd
  have hn (a : List (Edge p)) (r : NoiseRole) :
      Measurable (fun z : B => cacheNoise (cache z) (f z).fresh a r) :=
    cache_noise_measurable _ _ hys.tail hf a r
  let F (z : B) := (physicalTraverse q L k w.1.ofLp (Z z) g
    (cacheNoise (cache z) (f z).fresh)).value
  have hF : Measurable F := physicalTraverse_measurable q L k hg measurable_const hZ hn
  have hE (z : B) : fixedImpulse (p:=p) q L k g j w z=w.2-(z.1/2) • toLp 2 (F z) := by
    change w.2-(z.1/2) • toLp 2
      ((physicalTraverse q L k w.1.ofLp
        (cacheFromProjected ws (conditionalArray (P z)
          (projectionDirection z.1 (ws.map Prod.snd)) (f z).base)).1 g
        (cacheNoise (cacheFromProjected ws (conditionalArray (P z)
          (projectionDirection z.1 (ws.map Prod.snd)) (f z).base)).2 (f z).fresh))).value=_
    rw [hBe z,directionRows_eval,conditionedRows_eval]
    have ht : (List.map (fun r => r z) ys).tail=List.map (fun r => r z) ys.tail := by
      cases ys <;> rfl
    change w.2-(z.1/2) • toLp 2 ((physicalTraverse q L k w.1.ofLp (Z z) g
      (cacheNoise ((ws.map Prod.fst).zip (List.map (fun r => r z) ys).tail) (f z).fresh))).value=_
    rw [ht]
  rw [funext hE]
  exact measurable_const.sub ((measurable_fst.div_const 2).smul ((WithLp.measurable_toLp 2 (Vec d)).comp hF))

theorem fixedRead_measurable (q L ξ : ℝ) (k : ℕ) {g : Vec d→Vec d} (hg : Measurable g)
    (j : ℕ) (w : Phase d) : Measurable (fixedRead (p:=p) q L ξ k g j w) := by
  have hI := fixedImpulse_measurable (p:=p) q L k hg j w
  have hp : Measurable (fun z : ℝ×Realization d => positionRead p j z.2) :=
    (WithLp.measurable_toLp 2 (Vec d)).comp ((readVector_measurable _).comp measurable_snd)
  have hr : Measurable (fun z : ℝ×Realization d => refreshRead p j z.2) :=
    (WithLp.measurable_toLp 2 (Vec d)).comp ((readVector_measurable _).comp measurable_snd)
  exact (measurable_const.add ((measurable_fst.div_const 2).smul (hI.add hp))).prodMk
    ((hI.add (hr.const_smul (√ξ))).const_smul ((√(1+ξ))⁻¹))

theorem implementedStep_eq_fixedRead (hp : 1≤p) (q L ξ : ℝ) (k : ℕ) (g : Vec d→Vec d)
    (j : ℕ) (w : Phase d) (ω : Realization d) :
    implementedStep (p:=p) q L ξ k g j (w,ω)=
      fixedRead (p:=p) q L ξ k g j w (stepLength j ω,ω) := by
  let f := physicalFrame (k+1) ((source ω).step p j)
  change phaseFromCoords ((physicalCoreRun q L ξ k w.1.ofLp w.2.ofLp g f.g₁ f.g₂ f.base
    f.fresh f.position f.refresh).value.1)=_
  rw [physicalCoreRun_exact hp]
  let ws := physicalWeights p (k+1)
  let C := cacheFromProjected ws (conditionalArray w.2.ofLp
    (projectionDirection (stepLength j ω) (ws.map Prod.snd)) f.base)
  let F := (physicalTraverse q L k w.1.ofLp C.1 g (cacheNoise C.2 f.fresh)).value
  change phaseFromCoords (outerStep w.1.ofLp w.2.ofLp F f.position f.refresh
    ((1/2)*stepLength j ω) ξ) = _
  rw [show (1/2:ℝ)*stepLength j ω=stepLength j ω/2 from by ring]
  apply Prod.ext
  · change w.1+(stepLength j ω/2) • fixedImpulse (p:=p) q L k g j w (stepLength j ω,ω)+
      (stepLength j ω/2) • positionRead p j ω =
      w.1+(stepLength j ω/2) •
        (fixedImpulse (p:=p) q L k g j w (stepLength j ω,ω)+positionRead p j ω)
    rw [smul_add,add_assoc]
  · rfl

def spliceWhere (select : Address d→Bool) (ω : Realization d×Realization d) (a : Address d) : ℝ :=
  if select a then ω.2 a else ω.1 a

theorem spliceWhere_measurable (select : Address d→Bool) : Measurable (spliceWhere select) := by
  apply Measurable.of_eval
  intro j
  unfold spliceWhere
  split
  · exact (measurable_pi_apply j).comp measurable_snd
  · exact (measurable_pi_apply j).comp measurable_fst

theorem spliceWhere_law (select : Address d→Bool) :
    ((baseMeasure d).prod (baseMeasure d)).map (spliceWhere select) = baseMeasure d := by
  let μ := fun (_ : Bool) (_ : Address d) => gaussianReal 0 1
  let C := MeasurableEquiv.curry Bool (Address d) ℝ
  let X : (Bool×Address d→ℝ)→(Bool→Realization d) := C
  let F : (Bool→Realization d)→Realization d×Realization d := fun ω => (ω false,ω true)
  let tape := Measure.infinitePi (fun _ : Bool => baseMeasure d)
  have hC : (Measure.infinitePi (fun k : Bool×Address d => μ k.1 k.2)).map X=tape :=
    Measure.infinitePi_map_curry μ
  have hF : Measurable F := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  have hM : tape.map F=(baseMeasure d).prod (baseMeasure d) :=
    Measure.infinitePi_map_eval_prod (show false≠true by decide)
  rw [← hM,← hC,Measure.map_map hF C.measurable,
    Measure.map_map (spliceWhere_measurable select) (hF.comp C.measurable)]
  have hEq : spliceWhere select ∘ (F ∘ X) = fun (ω : Bool×Address d→ℝ) j => ω (select j,j) := by
    funext ω j
    cases h : select j <;> simp only [F,X,Function.comp_apply,spliceWhere,h,Bool.false_eq_true,ite_false,ite_true] <;> rfl
  rw [hEq]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (show Function.Injective (fun j : Address d => (select j,j)) from fun _ _ h => congrArg Prod.snd h)

def scalarSlot : Address d→Bool
  | .inl _ => true
  | .inr _ => false

theorem fixedRead_spliceScalar (q L ξ : ℝ) (k : ℕ) (g : Vec d→Vec d) (j : ℕ) (w : Phase d)
    (s : ℝ) (v : Realization d×Realization d) :
    fixedRead (p:=p) q L ξ k g j w (s,spliceWhere scalarSlot v)=fixedRead (p:=p) q L ξ k g j w (s,v.1) := by
  have hb : ((source (spliceWhere scalarSlot v)).step p j).base = ((source v.1).step p j).base := rfl
  have hf : ((source (spliceWhere scalarSlot v)).step p j).fresh = ((source v.1).step p j).fresh := rfl
  have hp : positionRead p j (spliceWhere scalarSlot v)=positionRead p j v.1 := rfl
  have hr : refreshRead p j (spliceWhere scalarSlot v)=refreshRead p j v.1 := rfl
  simp only [fixedRead,fixedImpulse,physicalFrame,hb,hf,hp,hr]

theorem actual_length_fibre_law (hp : 1≤p) (q L ξ : ℝ) (k : ℕ) {g : Vec d→Vec d}
    (hg : Measurable g) (j : ℕ) (w : Phase d) :
    blockKernel (fixedRead (p:=p) q L ξ k g j w) ∘ₘ lengthScalarLaw =
      blockKernel (implementedStep (p:=p) q L ξ k g j) w := by
  have hT := implementedStep_measurable hp q L ξ k hg j
  rw [blockKernel_mix _ (fixedRead_measurable (p:=p) q L ξ k hg j w),blockKernel_apply hT]
  have hTw : Measurable (fun ω => implementedStep (p:=p) q L ξ k g j (w,ω)) :=
    hT.comp (measurable_const.prodMk measurable_id)
  let μ := baseMeasure d
  conv_rhs =>
    rw [← spliceWhere_law (scalarSlot (d:=d)),Measure.map_map hTw (spliceWhere_measurable scalarSlot)]
  have he : (fun ω => implementedStep (p:=p) q L ξ k g j (w,ω)) ∘ spliceWhere scalarSlot =
      fixedRead (p:=p) q L ξ k g j w ∘ (fun z : Realization d×Realization d => (stepLength j z.2,z.1)) := by
    funext z
    change implementedStep (p:=p) q L ξ k g j (w,spliceWhere scalarSlot z)=_
    rw [implementedStep_eq_fixedRead hp]
    have hlen : stepLength j (spliceWhere scalarSlot z)=stepLength j z.2 := rfl
    rw [hlen,fixedRead_spliceScalar]
    rfl
  rw [he]
  let f := fun z : Realization d×Realization d => (stepLength j z.2,z.1)
  have hf : Measurable f := ((stepLength_measurable j).comp measurable_snd).prodMk measurable_fst
  rw [← Measure.map_map (fixedRead_measurable (p:=p) q L ξ k hg j w) hf]
  have hswap : f=Prod.map (stepLength (d:=d) j) id ∘ Prod.swap := rfl
  rw [hswap,← Measure.map_map ((stepLength_measurable j).prodMap measurable_id) measurable_swap,
    Measure.prod_swap,← Measure.map_prod_map _ _ (stepLength_measurable j) measurable_id,
    stepLength_law,Measure.map_id]


def positionSlot : Address d→Bool
  | .inr (⟨_,.position _⟩,_) => true
  | _ => false

def refreshSlot : Address d→Bool
  | .inr (⟨_,.refresh _⟩,_) => true
  | _ => false

def spliceOutput (z : (Realization d×Realization d)×Realization d) : Realization d :=
  spliceWhere refreshSlot (spliceWhere positionSlot z.1,z.2)

theorem spliceOutput_measurable (d : ℕ) : Measurable (spliceOutput (d:=d)) :=
  (spliceWhere_measurable refreshSlot).comp
    (((spliceWhere_measurable positionSlot).comp measurable_fst).prodMk measurable_snd)

theorem spliceOutput_law (d : ℕ) :
    (((baseMeasure d).prod (baseMeasure d)).prod (baseMeasure d)).map spliceOutput=baseMeasure d := by
  change Measure.map ((spliceWhere refreshSlot) ∘ Prod.map (spliceWhere positionSlot) id) _=_
  rw [← Measure.map_map (spliceWhere_measurable refreshSlot)
    ((spliceWhere_measurable positionSlot).prodMap measurable_id),
    ← Measure.map_prod_map _ _ (spliceWhere_measurable positionSlot) measurable_id,
    spliceWhere_law,Measure.map_id,spliceWhere_law]

theorem fixedImpulse_spliceOutput (q L : ℝ) (k : ℕ) (g : Vec d→Vec d) (j : ℕ) (w : Phase d)
    (s : ℝ) (v : (Realization d×Realization d)×Realization d) :
    fixedImpulse (p:=p) q L k g j w (s,spliceOutput v)=fixedImpulse (p:=p) q L k g j w (s,v.1.1) := rfl

theorem actual_fixed_length_whitened (q L ξ : ℝ) (hξ : 0<ξ) (k : ℕ) {g : Vec d→Vec d}
    (hg : Measurable g) (j : ℕ) (w : Phase d) (s : ℝ) :
    blockKernel (fixedRead (p:=p) q L ξ k g j w) s =
      (whitened (baseMeasure d) (fun ω => fixedImpulse (p:=p) q L k g j w (s,ω)) ξ).map
        (readPhysical w.1 (s/2) ξ) := by
  let μ := baseMeasure d
  let W := fun ω => fixedImpulse (p:=p) q L k g j w (s,ω)
  let G := positionRead (d:=d) p j
  let H := refreshRead (d:=d) p j
  have hW : Measurable W := (fixedImpulse_measurable q L k hg j w).comp
    (measurable_const.prodMk measurable_id)
  have hG : Measurable G := (WithLp.measurable_toLp 2 (Vec d)).comp (readVector_measurable _)
  have hH : Measurable H := (WithLp.measurable_toLp 2 (Vec d)).comp (readVector_measurable _)
  have hGl : μ.map G=stdGaussian (Space d) :=
    (vector_standard_withLp (d:=d) (VectorTag.position (p:=p) j)).map_eq
  have hHl : μ.map H=stdGaussian (Space d) :=
    (vector_standard_withLp (d:=d) (VectorTag.refresh (p:=p) j)).map_eq
  have hRead : Measurable (fun ω : Realization d => fixedRead (p:=p) q L ξ k g j w (s,ω)) :=
    (fixedRead_measurable q L ξ k hg j w).comp (measurable_const.prodMk measurable_id)
  let f (z : (Realization d×Space d)×Space d) : Phase d :=
    (w.1+(s/2) • (W z.1.1+z.1.2),(√(1+ξ))⁻¹ • (W z.1.1+√ξ • z.2))
  have hf : Measurable f := by
    have hW' := hW.comp (measurable_fst.comp measurable_fst :
      Measurable fun z : (Realization d×Space d)×Space d => z.1.1)
    unfold f
    fun_prop
  let split : ((Realization d×Realization d)×Realization d) → (Realization d×Space d)×Space d :=
    Prod.map (Prod.map id G) H
  have hsplit : Measurable split := (measurable_id.prodMap hG).prodMap hH
  have hsplitLaw : ((μ.prod μ).prod μ).map split =
      ((μ.prod (stdGaussian (Space d))).prod (stdGaussian (Space d))) := by
    rw [show split=Prod.map (Prod.map id G) H from rfl,
      ← Measure.map_prod_map _ _ (measurable_id.prodMap hG) hH,
      ← Measure.map_prod_map _ _ measurable_id hG,Measure.map_id,hGl,hHl]
  rw [blockKernel_apply (fixedRead_measurable (p:=p) q L ξ k hg j w),
    physical_pair_realized μ W hW hξ w.1 (s/2)]
  conv_lhs =>
    rw [← spliceOutput_law d,Measure.map_map hRead (spliceOutput_measurable d)]
  change Measure.map _ _=Measure.map f _
  have he : (fun ω => fixedRead (p:=p) q L ξ k g j w (s,ω)) ∘ spliceOutput = f ∘ split := by
    funext z
    have hG' : positionRead p j (spliceOutput z)=G z.1.2 := rfl
    have hH' : refreshRead p j (spliceOutput z)=H z.2 := rfl
    simp only [Function.comp_apply,fixedRead,fixedImpulse_spliceOutput,hG',hH',f,split,
      Prod.map_fst,Prod.map_snd,id_eq,W]
  rw [he,← Measure.map_map hf hsplit,hsplitLaw]

end
end ColdStartV13.VisitPhysicalFibreReadout

#print axioms ColdStartV13.VisitPhysicalFibreReadout.implementedStep_eq_fixedRead
#print axioms ColdStartV13.VisitPhysicalFibreReadout.actual_length_fibre_law

#print axioms ColdStartV13.VisitPhysicalFibreReadout.actual_fixed_length_whitened
