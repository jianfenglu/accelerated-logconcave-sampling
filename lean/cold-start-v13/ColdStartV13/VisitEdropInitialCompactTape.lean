import ColdStartV13.VisitImpulseCompactConditionalSource

namespace ColdStartV13.VisitEdropInitialCompactTape
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitImpulseTreeRestriction
open ColdStartV13.VisitImpulseCompactPhysicalCoeff
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.RelativeDeBruijn
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped BigOperators
noncomputable section
variable {p h d m : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total p (h+1)+1) d
local notation "S" => ℝ×ℝ

private def dotRead (β : ℝ) (e : Fin m→ℝ) (z : ArraySpace m d) : X :=
  WithLp.toLp 2 (fun i : Fin d=>∑ j,(e j/β)*z (j,i))

private theorem dotRead_eq (β : ℝ) (e : Fin m→ℝ) (z : ArraySpace m d) :
    dotRead β e z=(axis (d:=d) β e).adjoint z := by
  ext i
  exact (adjoint_apply_coord (fun j=>e j/β) z i).symm

/-- Return the physical root row of the rank-one replacement and the
replaced observation directly. On original finite precision support,
the second coordinate is exactly the normalized physical read. -/
def draw (a : S×((X×X)×Y)) : X×X :=
  let β := precisionGain a.1.2
  let e := full β (retained p (h+1) (ones (p:=p) (h:=h)) a.1.1)
  let V := β • a.2.1.1+Real.sqrt (1-β^2) • a.2.1.2
  (readBlock 0 a.2.2+(e 0/β) • (V-dotRead β e a.2.2),V)

private theorem full_measurable : Measurable (fun a : S=>
    full (precisionGain a.2) (retained p (h+1) (ones (p:=p) (h:=h)) a.1)) := by
  let e := fun a : S=>retained p (h+1) (ones (p:=p) (h:=h)) a.1
  have he (i : Fin (Total p (h+1))) : Measurable (fun a=>e a i) := by
    unfold e retained
    fun_prop
  have hb : Measurable (fun a : S=>precisionGain a.2) := by
    unfold precisionGain
    fun_prop
  apply measurable_pi_iff.mpr
  intro j
  induction j using Fin.lastCases with
  | cast i => simpa only [full,Fin.lastCases_castSucc] using he i
  | last =>
    simp only [full,Fin.lastCases_last]
    have hm : Measurable (fun a=>mass (e a)) :=
      Finset.measurable_sum _ (fun i _=>(he i).pow_const 2)
    exact Real.continuous_sqrt.measurable.comp ((hb.pow_const 2).sub hm)

private theorem dotRead_measurable {T : Type*} [MeasurableSpace T]
    (β : T→ℝ) (e : T→Fin m→ℝ) (G : T→ArraySpace m d)
    (hβ : Measurable β) (he : Measurable e) (hG : Measurable G) :
    Measurable (fun a=>dotRead (β a) (e a) (G a)) := by
  have h (i : Fin d) : Measurable (fun a=>∑ j,(e a j/β a)*G a (j,i)) := by
    apply Finset.measurable_sum
    intro j _
    have hev : Measurable (fun a=>G a (j,i)) :=
      (PiLp.continuous_apply 2 (fun _ : Fin m×Fin d=>ℝ) (j,i)).measurable.comp hG
    exact (((measurable_pi_apply j).comp he).div hβ).mul hev
  have hsum : Measurable (fun a : T=>fun i : Fin d=>∑ j,(e a j/β a)*G a (j,i)) :=
    measurable_pi_iff.mpr h
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d=>ℝ)).measurable.comp hsum

theorem draw_measurable : Measurable (draw (p:=p) (h:=h) (d:=d)) := by
  let A := S×((X×X)×Y)
  let β : A→ℝ := fun a=>precisionGain a.1.2
  let e : A→(Fin (Total p (h+1)+1)→ℝ) :=
    fun a=>full (β a) (retained p (h+1) (ones (p:=p) (h:=h)) a.1.1)
  let G : A→Y := fun a=>a.2.2
  let V : A→X := fun a=>β a • a.2.1.1+Real.sqrt (1-(β a)^2) • a.2.1.2
  have hβ : Measurable β := by unfold β precisionGain; fun_prop
  have he : Measurable e := (full_measurable (p:=p) (h:=h)).comp measurable_fst
  have hG : Measurable G := measurable_snd.comp measurable_snd
  have hV : Measurable V := by unfold V; fun_prop
  have hD : Measurable (fun a=>dotRead (β a) (e a) (G a)) :=
    dotRead_measurable β e G hβ he hG
  have hc : Measurable (fun a=>e a 0/β a) := ((measurable_pi_apply 0).comp he).div hβ
  have hZ : Measurable (fun a=>readBlock (0:Fin (Total p (h+1)+1)) (G a)) :=
    (readBlock (0:Fin (Total p (h+1)+1))).continuous.measurable.comp hG
  change Measurable (fun a=>(readBlock 0 (G a)+(e a 0/β a) •
    (V a-dotRead (β a) (e a) (G a)),V a))
  exact (hZ.add (hc.smul (hV.sub hD))).prodMk hV

theorem slice (hp : 1≤p) (s w : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (hw : 10≤w)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    let β := precisionGain w
    let e := full β (retained p (h+1) (ones (p:=p) (h:=h)) s)
    (((μ.prod (stdGaussian X)).prod (stdGaussian Y)).map
      (fun z=>draw (p:=p) (h:=h) ((s,w),z))) =
      ((sourceRetainedJoint μ (axis β e) β).fst).map
        (fun z=>(readBlock 0 z,normalizedRead β e z)) := by
  intro β e
  let V := fun z : (X×X)×Y=>β • z.1.1+Real.sqrt (1-β^2) • z.1.2
  let f := fun z : (X×X)×Y=>replaceProjection (axis β e) (V z) z.2
  let R := fun z : Y=>(readBlock 0 z,normalizedRead β e z)
  have hf : Measurable f := by unfold f V replaceProjection; fun_prop
  have hR : Measurable R := by unfold R; fun_prop
  let G := fun z : (X×X)×Y=>(f z,z.1.1)
  let ρ := (μ.prod (stdGaussian X)).prod (stdGaussian Y)
  have hG : Measurable G := hf.prodMk (measurable_fst.comp measurable_fst)
  change ρ.map (fun z=>draw (p:=p) (h:=h) ((s,w),z))=
    ((ρ.map G).map (Prod.fst : Y×X→Y)).map R
  rw [Measure.map_map measurable_fst hG]
  change ρ.map (fun z=>draw (p:=p) (h:=h) ((s,w),z))=(ρ.map f).map R
  rw [Measure.map_map hR hf]
  have hb : 0<β := (precisionGain_bounds hw).1
  have hβsq : (10/11:ℝ)≤β^2 := (precisionGain_bounds hw).2.1
  have hsProd : 0≤((1/16:ℝ)-s)*((1/16:ℝ)+s) :=
    mul_nonneg (sub_nonneg.mpr hs.2) (add_nonneg (by norm_num) hs.1)
  have hsSmall : s^2*2≤(1/128:ℝ) := by nlinarith only [hsProd]
  have hMass : mass (retained p (h+1) (ones (p:=p) (h:=h)) s)≤β^2 :=
    (retained_mass hp _ _).trans (hsSmall.trans (((by norm_num : (1:ℝ)/128≤10/11)).trans hβsq))
  have hJ := axis_unit (d:=d) hb e (fixed_norm _ _ hMass)
  apply congrArg (fun g : (X×X)×Y→X×X=>ρ.map g)
  funext z
  change (readBlock 0 z.2+(e 0/β) • (V z-dotRead β e z.2),V z)=
    (readBlock 0 (replaceProjection (axis β e) (V z) z.2),
      normalizedRead β e (replaceProjection (axis β e) (V z) z.2))
  have hRead (u : X) : readBlock (0:Fin (Total p (h+1)+1)) (axis β e u)=(e 0/β) • u := by
    ext i
    simp only [axis,readBlock_apply,lift_apply,PiLp.smul_apply,smul_eq_mul]
  rw [←axis_read β e,read_replacement (axis β e) hJ]
  simp only [dotRead_eq,replaceProjection,map_add,hRead]

end
end ColdStartV13.VisitEdropInitialCompactTape
#print axioms ColdStartV13.VisitEdropInitialCompactTape.draw_measurable
#print axioms ColdStartV13.VisitEdropInitialCompactTape.slice
