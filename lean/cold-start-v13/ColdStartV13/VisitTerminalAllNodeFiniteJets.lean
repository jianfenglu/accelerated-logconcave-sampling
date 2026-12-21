import ColdStartV13.VisitTerminalSharpAll
import ColdStartV13.VisitStackBoundedRealized
import ColdStartV13.VisitActualStackFullWitness
import ColdStartV13.VisitTerminalTaggedInputLogJets
namespace ColdStartV13.VisitTerminalAllNodeFiniteJets
open Set Real ContinuousLinearMap
open ColdStartV13.VisitTerminalAllLayers ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllVisitChart
open ColdStartV13.VisitTerminalRealizeInput ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitStackBoundedTriangular ColdStartV13.VisitStackBoundedRealized
open ColdStartV13.VisitStackAnalyticFibreChart ColdStartV13.VisitStackBoundedJetLinear
open ColdStartV13.VisitStackFiniteJetEnvelope ColdStartV13.VisitActualStackFullWitness
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitAncestralStack ColdStartV13.VisitStackNativeLeaves
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitContinuousReadoutGrowth ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitTerminalActualTreeShear ColdStartV13.VisitTerminalTreePrice
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshPhysicalTriple ColdStartV13.VisitFreshLocalRows
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 950000
variable {X Y Z D:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][NormedAddCommGroup Y][NormedSpace ℝ Y]
  [NormedAddCommGroup Z][NormedSpace ℝ Z][NormedAddCommGroup D][NormedSpace ℝ D]
abbrev FiniteJet (k:ℕ)(f:X→Y):=ContDiff ℝ ω f ∧ Bounded f k
theorem clm (k:ℕ)(L:X→L[ℝ]Y):FiniteJet k L:=⟨L.contDiff,linear L k⟩
theorem chain {k:ℕ}{f:X→Y}{g:Y→Z}(hf:FiniteJet k f)(hg:FiniteJet k g):FiniteJet k (g ∘ f):=⟨hg.1.comp hf.1,VisitStackFiniteJetEnvelope.comp g f hg.1 hf.1 hg.2 hf.2⟩
theorem prod {k:ℕ}{f:X→Y}{g:X→Z}(hf:FiniteJet k f)(hg:FiniteJet k g):FiniteJet k (fun x=>(f x,g x)):=
  ⟨hf.1.prodMk hg.1,VisitStackBoundedJetLinear.pair hf.1 hg.1 hf.2 hg.2⟩
theorem plus {k:ℕ}{f g:X→Y}(hf:FiniteJet k f)(hg:FiniteJet k g):FiniteJet k (f+g):=
  ⟨hf.1.add hg.1,VisitStackBoundedJetLinear.add hf.1 hg.1 hf.2 hg.2⟩
variable {I:Type*}[Fintype I]
theorem tuple {k:ℕ}(f:I→X→Y)(hf:∀i,FiniteJet k (f i)):FiniteJet k (fun x i=>f i x):=by
  classical
  let F:=fun x:X=>fun i:I=>f i x
  have hF:ContDiff ℝ ω F:=contDiff_pi.mpr (fun i=>(hf i).1)
  choose C hC hB using (fun i=>(hf i).2)
  let M:=1+∑i,C i
  have hM:1≤M:=le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>(hC i).trans' zero_le_one))
  refine ⟨hF,⟨M,hM,?_⟩⟩
  intro j hj hjk x
  apply ContinuousMultilinearMap.opNorm_le_bound (by linarith : 0≤M)
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (Finset.prod_nonneg (fun i _=>norm_nonneg _)))).2
  intro i
  let P:=ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:I=>Y) i
  have hD:=P.iteratedFDeriv_comp_left (x:=x) hF.contDiffAt (by simp : (j:ℕ∞ω)≤ω)
  have eq:(iteratedFDeriv ℝ j F x v) i=iteratedFDeriv ℝ j (f i) x v:=by
    change P (iteratedFDeriv ℝ j F x v)=_
    change P.compContinuousMultilinearMap (iteratedFDeriv ℝ j F x) v=_
    rw [←hD];rfl
  have hCM:C i≤M:=by
    have h:=Finset.single_le_sum (s:=Finset.univ) (f:=C) (fun l _=>(hC l).trans' zero_le_one) (Finset.mem_univ i)
    dsimp [M];linarith
  change ‖(iteratedFDeriv ℝ j F x v) i‖≤_;rw [eq]
  exact ((iteratedFDeriv ℝ j (f i) x).le_opNorm v).trans (mul_le_mul_of_nonneg_right ((hB i j hj hjk x).trans hCM) (Finset.prod_nonneg (fun l _=>norm_nonneg _)))

theorem set_jet (lvl:I→ℕ)(center:I→Bank X I Y→Z)(f:I→Z→Y→Y)(k depth:ℕ)
    (hc:∀i,FiniteJet k (center i))(hf:∀i,FiniteJet k (Function.uncurry (f i))):
    FiniteJet k (setLayer lvl center f depth):=by
  let A:=Bank X I Y
  have es:FiniteJet k (earlier (S:=X) (B:=Y) lvl depth):=by
    rw [←funext (select_eq (S:=X) (B:=Y) lvl depth)];exact clm k _
  have hR(i:I):FiniteJet k (fun a:A=>a.2 i):=clm k ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ X (I→Y)))
  have he(i:I):FiniteJet k (fun x:A=>if lvl i=depth then f i (center i (earlier lvl depth x)) (x.2 i) else x.2 i):=by
    by_cases h:lvl i=depth
    · simp only [h,ite_true];exact chain (prod (chain es (hc i)) (hR i)) (hf i)
    · simpa only [h,ite_false] using hR i
  exact prod (clm k (ContinuousLinearMap.fst ℝ X (I→Y))) (tuple _ he)

/-- Descendant-first, finite sibling layers, simultaneously forward and inverse. -/
theorem entire (lvl:I→ℕ)(center:I→Bank X I Y→Z)(f:I→Z→Y≃Y)(k depth:ℕ)
    (hc:∀i,FiniteJet k (center i))(hf:∀i,FiniteJet k (fun z:Z×Y=>f i z.1 z.2))
    (hi:∀i,FiniteJet k (fun z:Z×Y=>(f i z.1).symm z.2)):
    FiniteJet k (full lvl center f depth) ∧ FiniteJet k (full lvl center f depth).symm:=by
  induction depth with
  | zero => exact ⟨clm k (ContinuousLinearMap.id ℝ _),clm k (ContinuousLinearMap.id ℝ _)⟩
  | succ d ih =>
    exact ⟨chain (f:=layer lvl center f d) (g:=full lvl center f d) (set_jet lvl center (fun i z=>f i z) k d hc hf) ih.1,
      chain (f:=(full lvl center f d).symm) (g:=(layer lvl center f d).symm) ih.2 (set_jet lvl center (fun i z=>(f i z).symm) k d hc hi)⟩

theorem gather_jet {p h d:ℕ}(i:Clock p)(hi:i∈rootIndices p)(l:List (Clock p))(hl:l.length≤h)(k:ℕ):
    FiniteJet k (gather (d:=d) i hi l hl):=by
  induction l with
  | nil => exact clm k (ContinuousLinearMap.fst ℝ (Space d×Space d) (N p h→Space d×Space d))
  | cons j l ih =>
    have hl':l.length<h:=by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    let S:=ContinuousLinearMap.snd ℝ (Space d×Space d) (N p h→Space d×Space d)
    let P:=ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:N p h=>Space d×Space d) (atNode i hi l hl')
    exact prod (f:=gather i hi l hl'.le) (g:=P.comp S) (ih hl'.le) (clm k (P.comp S))

/-- Native entering center from the exact ancestral PROGRAM, pulled back on the true
gather of *this* node in the big bank. This is the equality needed before any jets
may be transported from a single chronology to the simultaneous terminal tree. -/
theorem center_native {d A K s:ℕ} {κ:ℝ} (hA:90≤A)(hK:16≤K)(hdy:K=2^s)(hCut:A^2≤K)
    {U:Space d→ℝ}(hk:1≤κ)(hsc:StrongConvexOn univ κ⁻¹ U)(hU:ContDiff ℝ 1 U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)(x₀:Space d)(hm:∀x,U x₀≤U x)
    (depth k:ℕ)(w:N (s*A) depth):
    let F:=posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hm
    ∃c:B (s*A) depth d→Space d,FiniteJet k c ∧ ∀g₁ g₂ (z:Input (s*A) (depth+1) d),
      c (earlier level (level w) (source g₁ g₂ z))=centerRay F g₁ g₂ w.val z:=by
  intro F
  let l:=rayPath w.val
  let i:=w.val.2.1
  have hL:l.length=level w:=by simp [l,rayPath,level]
  have hl:l.length≤depth:=hL ▸ w.property.1.le
  obtain ⟨R,P,hP,_,_,_,_,_,_,hRaw⟩:=actual_ancestral_fibre hA hK hdy hCut hk hsc hU hLip x₀ hm depth i l hl
  obtain ⟨e,he,_,hea,_,heb,_⟩:=chart_bounded P (realized_bounded hA hK hdy hCut hk hU hsc hLip x₀ hm hP k)
  let G:=gather (d:=d) i w.property.2 l hl
  refine ⟨VisitStackScaledPath.center P ∘ (e ∘ G),chain (chain (gather_jet i w.property.2 l hl k) ⟨hea,heb⟩)
    ⟨center_analytic P,center_bounded P k⟩,?_⟩
  intro g₁ g₂ z
  change VisitStackScaledPath.center P (e (gather i w.property.2 l hl (earlier level (level w) (source g₁ g₂ z))))=_
  rw [gather_earlier i w.property.2 l hl _ hL.le,gather_source,he,(hRaw g₁ g₂ z).1]
  exact (hRaw g₁ g₂ z).2

open ColdStartV13.VisitLocalRankTwoInverse ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitShift ColdStartV13.Quadrature ColdStartV13.QuadratureError
open ColdStartV13.VisitTerminalTerminalHead

theorem root_data {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E]{v:ℝ}{f:E×E→E}{k:ℕ}
    (h:BoundedFibres k (.root v f)):∃ e:E→E≃E,(∀z:E×E,e z.1 z.2=f z) ∧
      FiniteJet k (fun z:E×E=>e z.1 z.2) ∧ FiniteJet k (fun z:E×E=>(e z.1).symm z.2):=by
  cases h with
  | root _ _ e h ha hi hb hiB => exact ⟨e,h,⟨ha,hb⟩,⟨hi,hiB⟩⟩

theorem block_data {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E]{n:ℕ}{P:Program E n}
    {a b:ℝ}{f:E×(E×E)→E×E}{k:ℕ}(h:BoundedFibres k (.block P a b f)):
    ∃ e:E→(E×E)≃(E×E),(∀z:E×(E×E),e z.1 z.2=f z) ∧
      FiniteJet k (fun z:E×(E×E)=>e z.1 z.2) ∧ FiniteJet k (fun z:E×(E×E)=>(e z.1).symm z.2):=by
  cases h with
  | block _ _ _ _ e h ha hi hb hiB =>exact ⟨e,h,⟨ha,hb⟩,⟨hi,hiB⟩⟩

theorem native_whole_bank {d A K s:ℕ} {κ:ℝ} (hA:90≤A)(hK:16≤K)(hdy:K=2^s)(hCut:A^2≤K)
    {U:Space d→ℝ}(hk:1≤κ)(hsc:StrongConvexOn univ κ⁻¹ U)(hU:ContDiff ℝ 1 U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)(x₀:Space d)(hm:∀x,U x₀≤U x)
    (depth k:ℕ):
    let p:=s*A
    let F:=posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hm
    let hp:=(scheduled_row_inputs hA hK hdy hCut).1
    ∃ C:B p depth d≃B p depth d,FiniteJet k C ∧ FiniteJet k C.symm ∧
      ∀g₁ g₂ (z:Input p (depth+1) d),
        let y:=C (source g₁ g₂ z)
        y.1.1=z.1.1+(1/2:ℝ) • y.1.2 ∧
        y.1.2=comparisonZ g₁ g₂ z-∑j,primitiveWeight p hp 1 j • F.force (rootRadius p j) (F.rootSolve z.1.1 (comparisonZ g₁ g₂ z) j) ∧
        ∀w:N p depth,y.2 w=actualLocalReadout F g₁ g₂ w.val zeroGain z:=by
  intro p F hp
  let X:=Space d
  let rootF:=fun z:X×X=>z.2-∑j,primitiveWeight p hp 1 j • F.force (rootRadius p j) (F.rootSolve z.1 z.2 j)
  let P₀:Program X 0:=.root ((1:ℝ)/2) rootF
  have hR:Realized F hp Radii.root P₀:=Realized.root 1 (by constructor <;> norm_num) rootF (fun _=>rfl)
  obtain ⟨r,hr,hrA,hrI⟩:=root_data (realized_bounded hA hK hdy hCut hk hU hsc hLip x₀ hm hR k)
  choose c hc hread using center_native hA hK hdy hCut hk hsc hU hLip x₀ hm depth k
  have each (w:N p depth):∃e:X→(X×X)≃(X×X),FiniteJet k (fun z:X×(X×X)=>e z.1 z.2) ∧
      FiniteJet k (fun z:X×(X×X)=>(e z.1).symm z.2) ∧ ∀g₁ g₂ (z:Input p (depth+1) d),
      e (centerRay F g₁ g₂ w.val z) (actualW w.val z,actualG g₁ g₂ w.val z)=actualLocalReadout F g₁ g₂ w.val zeroGain z:=by
    let rad:=radius (Precision.q A K) w.val.2.1 (rayPath w.val)
    have hr₀:=radius_bounds F.q_pos F.q_ceil w.val.2.1 (rayPath w.val)
    obtain ⟨e,hfit,hform,_,_⟩:=actual_local_block_diffeomorphism_three hA hK hdy hCut hk hsc hU hLip x₀ hm w.val zeroGain
    let f:=fun z:X×(X×X)=>e z.1 z.2
    have hApp:Realized F hp (Radii.root.append rad hr₀.1) (.block P₀ 0 0 f):=by
      apply Realized.append hR rad hr₀.1 hr₀.2 zeroGain 0 0 f
      intro z;exact (hform z.1 z.2).trans rfl
    obtain ⟨e',hee,ha,hi⟩:=block_data (realized_bounded hA hK hdy hCut hk hU hsc hLip x₀ hm hApp k)
    exact ⟨e',ha,hi,fun g₁ g₂ z=>(hee (centerRay F g₁ g₂ w.val z,(actualW w.val z,actualG g₁ g₂ w.val z))).trans (hfit g₁ g₂ z).symm⟩
  choose e hF hI hphys using each
  let M:=full level c e depth
  have H:=entire level c e k depth hc hF hI
  let R:=extend (Equiv.refl X) (id:X→X) r
  have rF:FiniteJet k R:=prod (clm k (ContinuousLinearMap.fst ℝ X X)) hrA
  have rI:FiniteJet k R.symm:=prod (clm k (ContinuousLinearMap.fst ℝ X X)) hrI
  let J:=R.trans (shear (1/2))
  have shF:FiniteJet k (shear (D:=X) (1/2)):=clm k (VisitTerminalTerminalHead.L (D:=X) (1/2))
  have shI:FiniteJet k (shear (D:=X) (1/2)).symm:=by
    rw [show (⇑(shear (D:=X) (1/2)).symm)=VisitTerminalTerminalHead.L (D:=X) (-(1/2:ℝ)) from funext (fun z=>by
      refine Prod.ext ?_ rfl;change z.1-(1/2:ℝ) • z.2=z.1+(-(1/2:ℝ)) • z.2;rw [neg_smul,sub_eq_add_neg])]
    exact clm k _
  let H₀:=Equiv.prodCongr J (Equiv.refl (N p depth→X×X))
  let C:=M.trans H₀
  let pf:=ContinuousLinearMap.fst ℝ (X×X) (N p depth→X×X)
  let ps:=ContinuousLinearMap.snd ℝ (X×X) (N p depth→X×X)
  have fH:FiniteJet k H₀:=prod (chain (f:=pf) (g:=J) (clm k pf) (chain (f:=R) (g:=shear (1/2)) rF shF)) (clm k ps)
  have iH:FiniteJet k H₀.symm:=prod (chain (f:=pf) (g:=J.symm) (clm k pf) (chain (f:=(shear (D:=X) (1/2)).symm) (g:=R.symm) shI rI)) (clm k ps)
  refine ⟨C,chain (f:=M) (g:=H₀) H.1 fH,chain (f:=H₀.symm) (g:=M.symm) iH H.2,?_⟩
  intro g₁ g₂ z y
  have hbase:(M (source g₁ g₂ z)).1=(source g₁ g₂ z).1:=unchanged level c e depth _
  have hou:y.1.2=r z.1.1 (comparisonZ g₁ g₂ z):=by
    change r (M (source g₁ g₂ z)).1.1 (M (source g₁ g₂ z)).1.2=_
    rw [hbase];rfl
  refine ⟨?_,hou.trans (hr (z.1.1,comparisonZ g₁ g₂ z)),?_⟩
  · change (M (source g₁ g₂ z)).1.1+(1/2:ℝ) • y.1.2=_
    rw [hbase];rfl
  · intro w
    change (full level c e depth (source g₁ g₂ z)).2 w=_
    rw [every_row];simp only [show level w<depth from w.property.1,ite_true,hread]
    exact hphys w g₁ g₂ z

/-- Version transfer is POINTWISE, by surjectivity from a deterministic original full
bank at every individual x. It is not a statement of equality in distribution. -/
theorem same_bank {d A K s:ℕ}{κ:ℝ}(hA:90≤A)(hK:16≤K)(hdy:K=2^s)(hCut:A^2≤K){U:Space d→ℝ}
    (hk:1≤κ)(hsc:StrongConvexOn univ κ⁻¹ U)(hU:ContDiff ℝ 1 U)(hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)(x₀:Space d)(hm:∀x,U x₀≤U x)
    (depth k:ℕ)(E:B (s*A) depth d≃B (s*A) depth d):
    let p:=s*A
    let F:=posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hm
    let hp:=(scheduled_row_inputs hA hK hdy hCut).1
    (∀g₁ g₂ (z:Input p (depth+1) d),let y:=E (source g₁ g₂ z)
       y.1.1=z.1.1+(1/2:ℝ) • y.1.2 ∧
       y.1.2=comparisonZ g₁ g₂ z-∑j,primitiveWeight p hp 1 j • F.force (rootRadius p j) (F.rootSolve z.1.1 (comparisonZ g₁ g₂ z) j) ∧
       ∀w:N p depth,y.2 w=actualLocalReadout F g₁ g₂ w.val zeroGain z)→FiniteJet k E ∧ FiniteJet k E.symm:=by
  intro p F hp he
  obtain ⟨M,ha,hi,hM⟩:=native_whole_bank hA hK hdy hCut hk hsc hU hLip x₀ hm depth k
  have eq:E=M:=by
    ext1 x
    let z:=draw 0 0 x
    have hz:source 0 0 z=x:=realized 0 0 x
    obtain ⟨hY,hB,hN⟩:=he 0 0 z
    obtain ⟨mY,mB,mN⟩:=hM 0 0 z
    rw [hz] at hY hB hN mY mB mN
    have q₀:(E x).1.2=(M x).1.2:=hB.trans mB.symm
    exact Prod.ext (Prod.ext ((hY.trans (by rw [q₀,mY])) ) q₀) (funext (fun w=>(hN w).trans (mN w).symm))
  exact eq.symm ▸ ⟨ha,hi⟩
end
end ColdStartV13.VisitTerminalAllNodeFiniteJets
#print axioms ColdStartV13.VisitTerminalAllNodeFiniteJets.same_bank
