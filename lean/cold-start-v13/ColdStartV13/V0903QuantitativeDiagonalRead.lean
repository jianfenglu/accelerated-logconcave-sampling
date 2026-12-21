import ColdStartV13.VisitTerminalNativeUpperPhysical
import ColdStartV13.V0903SpareKLReduction
import ColdStartV13.V0903DiagonalNativeTower
import ColdStartV13.VisitTerminalBetaPaddedFreshRows
import ColdStartV13.VisitTerminalNativeUpperReadFields
import ColdStartV13.V0903QuantitativePaddedKL

/-! The D1 projection from the lifted bank is exactly the retained
diagonal O_(1/p) on the original unattenuated, two-noise law. -/
namespace ColdStartV13.V0903QuantitativeDiagonalRead
open Set MeasureTheory ProbabilityTheory Real ContinuousLinearMap WithLp
open VisitTerminalPaddedFrame
open VisitTerminalSpareRotation (r u v upperSpare upperLast)
open VisitTerminalFreeAxes (inflate coefficients)
open VisitTerminalNativeRows (rows free)
open VisitTerminalRankLift (gain L)
open VisitTerminalCalibratedDirect (lo hi)
open VisitTerminalSpareNativeLaw (spareRead join)
open VisitTerminalBetaRowNormal (betaPath exact_endpoint)
open VisitTerminalNoisyRow (obs)
open VisitTerminalComplementLift (vec)
open VisitTerminalBetaFullNativeB0Law (X B S)
open VisitTerminalActualUpperLaw (pack)
open VisitNativeTraceRead (peek)
open V0903SpareKLReduction (upper)
noncomputable section
variable {m d : ℕ}
abbrev Labelled (m d:ℕ):=(X d×(Fin m→X d))×(X d×X d)

def take (z : X d×VisitTerminalBPPaddedMomentum.New m d) : Labelled m d :=
  ((z.1,fun i=>toLp 2 (fun j=>z.2 (some i.castSucc,j))),
    toLp 2 (fun j=>z.2 (some (Fin.last m),j)),toLp 2 (fun j=>z.2 (none,j)))

def read (a : C m) (z : Labelled m d) :=
  inflate (rows z.1.2) (sp m) (gs m) z.2.1 z.2.2 a

theorem take_read (z : X d×VisitTerminalBPPaddedMomentum.New m d) (a : C m) :
    read a (take z)=(VisitTerminalComplementLift.lift a).adjoint z.2 := by
  let K:=VisitTerminalBPPaddedMomentum.pack m d
  let w : S m d×X d:=((z.1,(K.symm z.2).ofLp.1),(K.symm z.2).ofLp.2)
  have eW : K (toLp 2 (w.1.2,w.2))=z.2 :=K.apply_symm_apply _
  rw [←eW,VisitTerminalBetaPaddedFreshRows.actual a w]
  change _=VisitTerminalFrozenSide.slot a w
  rw [←VisitTerminalFrozenSide.erase w (0:X d) a,VisitTerminalNativeProjected.bank_inflate]
  rfl

theorem raw (η : Fin m→ℝ) (i : Fin m) (hm:∑j,(η j)^2≤1/128)
    (p:ℝ) (hp:10≤p) (old:S m d) (g₀ g₁:X d) :
    let δ := (rho η)⁻¹
    let n := ncol η i
    let e := act η
    let l := ldir η
    let a := (gain p)⁻¹ • L l p (δ^2) e
    let x := peek (Fin.last m) old
    let q : Labelled m d:=((pack old).1,upperSpare p δ x g₀ g₁,upperLast p δ x g₀ g₁)
    ((q.1.1,read n q),read a q)=
      lo (fun z:S m d=>z.1) (fun z j=>peek j.castSucc z) (peek (Fin.last m))
        η i (1/p) p ((old,g₀),g₁) := by
  intro δ n e l a x q
  let R:=rows (fun j : Fin m=>peek j.castSucc old)
  let T:=inflate R (sp m) (gs m) x g₀
  have ss : inner ℝ (sp m) (sp m)=1 := by simp only [sp,axes,ite_true]
  have gg : inner ℝ (gs m) (gs m)=1 := by simp only [gs,axes,ite_true]
  have sg : inner ℝ (sp m) (gs m)=0 := by simp [sp,gs,axes]
  have native:=coefficients R (sp m) (gs m) x g₀ g₁ p δ ss gg sg
    (free (fun j:Fin m=>peek j.castSucc old)).1 (free (fun j:Fin m=>peek j.castSucc old)).2
  have eq (v:C m) : read v q=VisitTerminalNoisyRow.lift T l p (δ^2) g₁ v :=
    congrArg (fun F:C m→L[ℝ]X d=>F v) native.symm
  rw [eq n,eq a]
  have pa:=V0903DiagonalFactor.physical η i hm hp T g₁
  have pp:=congrArg (fun h:X d×X d=>((old.1,h.1),h.2)) pa
  change ((old.1,VisitTerminalNoisyRow.lift T l p (δ^2) g₁ n),VisitTerminalNoisyRow.lift T l p (δ^2) g₁ a)=_
  rw [pp]
  obtain ⟨he,hl,hle,hln,hen,hn,hχ,hχ'⟩:=dirs η i hm
  have heq:= (exact_endpoint l e n hl he hle hln hen hn hχ hχ' hp).2
  rw [show betaPath e (e-l) (gain p)=VisitTerminalReadGeometry.path l e (δ^2) p (1/p) from heq]
  dsimp only [VisitTerminalReadGeometry.path,VisitTerminalFixedHClock.noiseSD,
    VisitTerminalCalibratedDirect.lo,VisitTerminalNoisyRow.obs]
  change ((old.1,T n),T ((gain p) • (e+(1/p) • (e-l)))+((gain p)*√(1/p-δ^2*(1/p)^2)) • g₁)=
    ((old.1,T n),(gain p) • (T (e+(1/p) • (e-l))+√(1/p-δ^2*(1/p)^2) • g₁))
  rw [ContinuousLinearMap.map_smul,smul_add,smul_smul]
theorem measurable_take : Measurable (take (m:=m) (d:=d)) := by
  let arr (i:Option (Fin (m+1))) : X d×VisitTerminalBPPaddedMomentum.New m d→X d :=
    fun z=>toLp 2 (fun j=>z.2 (i,j))
  have ma (i) : Measurable (arr i) := (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval (fun j=>(measurable_pi_apply (i,j)).comp ((WithLp.measurable_ofLp 2 _).comp measurable_snd)))
  exact (measurable_fst.prodMk (Measurable.of_eval fun j:Fin m=>ma (some j.castSucc))).prodMk
    ((ma (some (Fin.last m))).prodMk (ma none))

set_option maxHeartbeats 1200000 in
theorem measurable_read (q:C m) : Measurable (read (d:=d) q) := by
  have body:Measurable (fun z:Labelled m d=>z.1.2):=measurable_snd.comp measurable_fst
  have mS:Measurable (fun z:Labelled m d=>z.2.1):=measurable_fst.comp measurable_snd
  have mG:Measurable (fun z:Labelled m d=>z.2.2):=measurable_snd.comp measurable_snd
  have mRows:Measurable (fun z:Labelled m d=>rows z.1.2):=VisitTerminalNativeRows.measurable_rows.comp body
  have hR:Measurable (fun z:Labelled m d=>rows z.1.2 q):=((apply ℝ (X d) q).continuous.measurable.comp mRows)
  change Measurable (fun z:Labelled m d=>rows z.1.2 q+(inner ℝ (sp m) q) • z.2.1+(inner ℝ (gs m) q) • z.2.2)
  exact (hR.add (mS.const_smul (inner ℝ (sp m) q))).add (mG.const_smul (inner ℝ (gs m) q))

/-- Law of the genuine two retained rows of the padded bank. This
eliminates the lower entropy on an independently realized gain curve. -/
theorem projection (μ : Measure (S m d)) [IsProbabilityMeasure μ]
    (η : Fin m→ℝ) (i : Fin m) (hm:∑j,(η j)^2≤1/128)
    (p:ℝ) (hp:10≤p) (P : Measure (X d×VisitTerminalBPPaddedMomentum.New m d)) :
    let γ:=stdGaussian (X d)
    let x:=peek (Fin.last m) (d:=d)
    let s:=fun z:S m d=>(pack z).1
    let δ:=(rho η)⁻¹
    let n:=ncol η i
    let a:=(gain p)⁻¹ • L (ldir η) p (δ^2) (act η)
    let R:=fun z:X d×VisitTerminalBPPaddedMomentum.New m d=>
       ((z.1,(VisitTerminalComplementLift.lift n).adjoint z.2),(VisitTerminalComplementLift.lift a).adjoint z.2)
    P.map take=upper μ s x p δ →
    P.map R=((μ.prod γ).prod γ).map
      (lo (fun z:S m d=>z.1) (fun z j=>peek j.castSucc z) x η i (1/p) p) := by
  intro γ x s δ n a R hP
  let F:=fun z:Labelled m d=>((z.1.1,read n z),read a z)
  have mF : Measurable F := ((measurable_fst.comp measurable_fst).prodMk (measurable_read n)).prodMk (measurable_read a)
  let A:=(MeasurableEquiv.prodAssoc : (S m d×X d)×X d≃ᵐS m d×(X d×X d))
  let U:=fun z:S m d×(X d×X d)=>(s z.1,upperSpare p δ (x z.1) z.2.1 z.2.2,upperLast p δ (x z.1) z.2.1 z.2.2)
  have mS : Measurable s := measurable_fst.comp (VisitTerminalActualUpperLaw.equiv d m).continuous.measurable
  have mX : Measurable x := (peek (Fin.last m) (d:=d)).continuous.measurable
  have mU : Measurable U := by dsimp [U,upperSpare,upperLast];fun_prop
  have eR : R=F ∘ take := funext (fun z=>Prod.ext (Prod.ext rfl (take_read z n).symm) (take_read z a).symm)
  rw [eR,←Measure.map_map mF measurable_take,hP]
  change ((μ.prod (γ.prod γ)).map U).map F=_
  rw [←(measurePreserving_prodAssoc μ γ γ).map_eq,Measure.map_map mU A.measurable,
    Measure.map_map mF (mU.comp A.measurable)]
  exact congrArg (Measure.map · ((μ.prod γ).prod γ)) (funext (fun z=>raw η i hm p hp z.1.1 z.1.2 z.2))

set_option maxHeartbeats 1200000 in
/-- The actual upper observation after adjoining one independent white
axis is, in all labelled coordinates jointly, the original two-slot
rank lift. The equality uses the native free-axis rotation in law,
not a pointwise identification of the two Gaussian draws. -/
theorem full (μ Γ : Measure (S m d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure Γ]
    (η : Fin m→ℝ) (i : Fin m) (hm:∑j,(η j)^2≤1/128) {p:ℝ} (hp:10≤p) :
    let γ:=stdGaussian (X d)
    let x:=peek (Fin.last m) (d:=d)
    let s:=fun z:S m d=>(pack z).1
    let δ:=(rho η)⁻¹
    let U:=V0903QuantitativePaddedKL.rotate (d:=d) η i hm p hp
    let P:=(Γ.prod γ).map (V0903QuantitativePaddedLaw.push U)
    let H:=hi (fun z:S m d=>z.1) (fun z j=>peek j.castSucc z) x η p
    Γ.map pack=(μ.prod γ).map H → P.map take=upper μ s x p δ := by
  intro γ x s δ U P H he
  let W:=V0903QuantitativePaddedLaw.push U
  let a:=u p δ/r p δ
  let b:=v p δ/r p δ
  let B:=VisitTerminalActualUpperLaw.Block d m
  let F:=fun z:VisitTerminalActualUpperLaw.Block d m×X d=>(z.1.1,join a b (z.1.2,z.2))
  let pk : S m d→B:=pack
  have mP : Measurable pk := (VisitTerminalActualUpperLaw.equiv d m).continuous.measurable
  have mS : Measurable s := measurable_fst.comp mP
  have mX : Measurable x := (peek (Fin.last m) (d:=d)).continuous.measurable
  have mF : Measurable F := by dsimp [F,join];fun_prop
  have reg : (take ∘ W)=F ∘ Prod.map pk id := by
    funext z
    rcases z with ⟨w,y⟩
    have enc(j:Option (Fin (m+1)))(t:Fin d):
        (W (w,y)).2 (j,t)=V0903QuantitativeOrthogonal.axis a b
          (fun k:Option (Fin (m+1))=>k.elim (y t) (fun l=>w.2 (l,t))) j:=rfl
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ ?_)
    · funext j;apply PiLp.ext;intro t
      change (W (w,y)).2 (some j.castSucc,t)=w.2 (j.castSucc,t)
      rw [enc]
      rw [V0903QuantitativeOrthogonal.axis,ite_eq_right (Fin.castSucc_ne_last j)]
      rfl
    · apply PiLp.ext;intro t
      change (W (w,y)).2 (some (Fin.last m),t)=a*w.2 (Fin.last m,t)+b*y t
      rw [enc]
      rw [V0903QuantitativeOrthogonal.axis,ite_eq_left rfl]
      rfl
    · apply PiLp.ext;intro t;rfl
  have mH : Measurable H := by
    have mb:Measurable (fun z:S m d=>fun j:Fin m=>peek j.castSucc z):=Measurable.of_eval (fun j:Fin m=>(peek j.castSucc).continuous.measurable)
    exact (VisitTerminalCalibratedDirect.measurable_hi (fun z:S m d=>z.1) measurable_fst _ mb x mX η).comp (measurable_const.prodMk measurable_id)
  have g1 : (Γ.prod γ).map (Prod.map pk (id:X d→X d))=(Γ.map pk).prod γ := by
    rw [←Measure.map_prod_map Γ γ mP measurable_id,Measure.map_id]
  have g2 : ((μ.prod γ).map H).prod γ=((μ.prod γ).prod γ).map (Prod.map H id) := by
    rw [←Measure.map_prod_map _ _ mH measurable_id,Measure.map_id]
  change ((Γ.prod γ).map W).map take=_
  rw [Measure.map_map measurable_take W.continuous.measurable,reg,←Measure.map_map mF (mP.prodMap measurable_id),
    g1,show Γ.map pk=(μ.prod γ).map H from he,g2,Measure.map_map mF (mH.prodMap measurable_id)]
  have hδ : δ^2<p := by
    have hk : δ^2≤128/127:=(dirs η i hm).2.2.2.2.2.2.2
    linarith
  have amp:=VisitTerminalPaddedSpareBound.amplitude η i hm hp
  let A:=(MeasurableEquiv.prodAssoc : (S m d×X d)×X d≃ᵐS m d×(X d×X d))
  let G:=fun z:S m d×(X d×X d)=>(s z.1,join a b (spareRead p δ (x z.1) z.2.1,z.2.2))
  have mG : Measurable G := by dsimp [G,join,spareRead];fun_prop
  rw [V0903SpareKLReduction.upper,VisitTerminalSpareNativeLaw.law μ s x mS mX hδ]
  change _=(μ.prod (γ.prod γ)).map G
  rw [←(measurePreserving_prodAssoc μ γ γ).map_eq,Measure.map_map mG A.measurable]
  congr 1
  funext z
  change (s z.1.1,join a b ((H z.1).2,z.2))=(s z.1.1,join a b (spareRead p δ (x z.1.1) z.1.2,z.2))
  let σ:=VisitSparePhysical.spareGain (VisitSubarrayCoordinates.spareCompletion η) (Fin.last m) (gain p)
  have hr:r p δ=σ:=amp.1
  have ht:δ*VisitTerminalSpareRotation.t p=√(1-σ^2):=amp.2
  dsimp only [H,hi,spareRead]
  rw [hr,ht]

end
end ColdStartV13.V0903QuantitativeDiagonalRead
#assert_standard_axioms ColdStartV13.V0903QuantitativeDiagonalRead.take_read
#assert_standard_axioms ColdStartV13.V0903QuantitativeDiagonalRead.raw

#assert_standard_axioms ColdStartV13.V0903QuantitativeDiagonalRead.projection

#assert_standard_axioms ColdStartV13.V0903QuantitativeDiagonalRead.full
