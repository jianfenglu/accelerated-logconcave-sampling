import ColdStartV13.VisitTerminalNoisyAudit
namespace ColdStartV13.VisitTerminalTrueWeak
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitStackPriceCalculus
open scoped NNReal ENNReal
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalActualTreeShear ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTerminalRealizeInput
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitTerminalAllVisitChart
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableBounds ColdStartV13.GibbsCurvature
open ColdStartV13.GainActualForwardClock ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitContinuousReadoutGrowth
open ColdStartV13.ExponentialSquareMoment ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.VisitTerminalSharpShear
open ColdStartV13.VisitTerminalNativeMarks ColdStartV13.VisitTerminalNativeLikelihood
open ColdStartV13.VisitTerminalWeakMarks ColdStartV13.VisitTerminalInputProbability
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalGaussianScore ColdStartV13.VisitTerminalRankLift
open ColdStartV13.VisitTerminalSpatialMotion ColdStartV13.VisitTerminalReadGeometry
noncomputable section
set_option maxHeartbeats 1150000
def Tests {m d:ℕ} (μ:Measure (State d (m+1))) (f:State d (m+1)→ℝ) (η:Fin m→ℝ) (i:Fin m) (h p:ℝ) (q:Space d) (J:Space d→ℝ) : Prop :=
  ∀(φ:Space d×(Space d×Space d)→ℝ) (_:ContDiff ℝ 1 φ) (K:ℝ) (_:∀x,‖φ x‖≤K ∧ ‖fderiv ℝ φ x‖≤K),
    let law:=tapeLaw μ
    let d₀:=oldDen f
    let χ:=(rho η)⁻¹^2
    let l:=ldir η
    let e:=act η
    let r:=path l e χ p h
    let v:=speed l e χ p h
    let T:=read (S:=Space d) (E:=Space d) (ncol η i) r
    let u:=fun x=>fderiv ℝ (Real.log ∘ d₀) (old x) (q,0)+J x.1
    let z:=fun x=>source d₀ x q l
    let a:=fun x=>source d₀ x q (e-l)
    (∫x,fderiv ℝ φ (T x) (q,0) ∂law)=(∫x,φ (T x)*J x.1 ∂law)-(∫x,φ (T x)*law[u | (inferInstance:MeasurableSpace (Space d×(Space d×Space d))).comap T] x ∂law) ∧
    (∫x,fderiv ℝ φ (T x) (0,(0,q)) ∂law)=(∫x,φ (T x)*inner ℝ q (line r x) ∂law)-
      (∫x,φ (T x)*law[fun y=>gain p*(z y+(1+h)*a y) | (inferInstance:MeasurableSpace (Space d×(Space d×Space d))).comap T] x ∂law) ∧
    (∫x,φ (T x)*inner ℝ q (line v x) ∂law)=(∫x,φ (T x)*law[fun y=>gain p*a y | (inferInstance:MeasurableSpace (Space d×(Space d×Space d))).comap T] x ∂law)
theorem force2 {m d rows:ℕ} {a L:ℝ} (F:ComparisonTableTree.Frame rows a L (Space d))
    (μ:Measure (State d (m+1))) [IsProbabilityMeasure μ] (hM:HasMoment μ) (q:Space d) :
    MemLp (fun x:Tape (Space d) (C m) (Space d)=>inner ℝ q (F.force (Real.sqrt (3/4)) x.1)) 2 (tapeLaw μ) := by
  let f:=F.force (Real.sqrt (3/4))
  have h := F.force_lip (Real.sqrt_pos.2 (by norm_num:0<(3/4:ℝ))) (by rw [Real.sqrt_le_one];norm_num)
  have hc: Continuous (fun x:Tape (Space d) (C m) (Space d)=>inner ℝ q (f x.1)) :=
    continuous_const.inner (h.continuous.comp continuous_fst)
  apply PolynomialMoment.memLp_two_of_growth (moment μ hM) hc.aestronglyMeasurable (C:=‖q‖*((F.lip:ℝ)+‖f 0‖)) 1
  apply ae_of_all;intro x
  have hh: ‖f x.1-f 0‖ ≤(F.lip:ℝ)*‖x.1‖ := by simpa only [dist_eq_norm,sub_zero] using h.dist_le_mul x.1 0
  have hd:‖f x.1‖≤(F.lip:ℝ)*‖x‖+‖f 0‖ :=
    (norm_le_norm_sub_add (f x.1) (f 0)).trans (add_le_add (hh.trans (mul_le_mul_of_nonneg_left (norm_fst_le x) F.lip.coe_nonneg)) le_rfl)
  rw [pow_one,mul_assoc]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hd.trans
    (by nlinarith only [mul_nonneg (norm_nonneg (f 0)) (norm_nonneg x),F.lip.coe_nonneg])) (norm_nonneg _))
theorem actual {d A K s:ℕ} [Nontrivial (Space d)] {κ:ℝ} (hA:90≤A) (hK:16≤K) (hdy:K=2^s) (hCut:A^2≤K)
    {U:Space d→ℝ} (hk:1≤κ) (hSC:StrongConvexOn univ κ⁻¹ U) (hU:ContDiff ℝ 1 U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:Space d) (hmode:∀x,U x₀≤U x) (depth:ℕ) (hd:depth≤K) :
    let p:=s*A
    let F:=posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let m:=physicalCount p depth+size p depth
    let n:=M p depth
    let last:=Fin.last m
    ∃ C:State d n≃State d n, ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧
      (∀x,peek last (C x)=peek last x) ∧ (∀ g₁ g₂ x,let z := draw g₁ g₂ (VisitTerminalFullArrayPack.pack p depth d x)
        (C x).1=rootReadout F g₁ g₂ 1 z ∧ (C x).1=x.1+(1/2:ℝ) • peek (slot none) (C x) ∧
        ∀w:N p depth,(peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x))=
          actualLocalReadout F g₁ g₂ w.val zeroGain z) ∧
      ∀ {ξ:ℝ} (_:0<ξ) (hist:ℕ→ℝ×ℝ) (j t:ℕ) (g₁ g₂:ℝ) (ζ:Fin (paddedRows p (depth+1) (size p depth) g₁ g₂).length→ℝ)
          (_:∀i,0≤ζ i) (_:∀i,ζ i≤1),
        let hh:=congrArg (·+1) (paddedRows_length p (depth+1) (size p depth) g₁ g₂)
        let μ:=reindex hh (inputLaw F depth ξ hist j (depth+1) (size p depth) t g₁ g₂ (paths p depth) ζ)
        let ν:=μ.map C
        IsProbabilityMeasure ν ∧ HasMoment ν ∧ ∃f:State d n→ℝ,ν=densityLaw (vol d n) f ∧ ContDiff ℝ 2 f ∧
          (∀x,0<f x) ∧ fourth ν f≠⊤ ∧
          tapeLaw ν=densityLaw (VisitTerminalFreshDensity.ambient (ref m d)) (den (oldDen f)) ∧
          ∀(η:Fin m→ℝ) (i:Fin m) (_:∑a,(η a)^2≤1/128) {h p₁:ℝ} (_:0≤h) (_:h≤1/10) (_:10≤p₁) (_:h*(p₁+2)≤3/2) (q:Space d), Tests ν f η i h p₁ q (fun y=>inner ℝ q (F.force (Real.sqrt (3/4)) y)) := by
  intro p F m n last
  obtain ⟨C,hC,hI,hfix,hread,hS⟩:=VisitTerminalNoisyCertificate.source hA hK hdy hCut hk hSC hU hLip x₀ hmode depth hd
  refine ⟨C,hC,hI,hfix,hread,?_⟩
  intro ξ hξ hist j t g₁ g₂ ζ h0 h1 hh μ ν
  obtain ⟨hν,hM,f,hf,hReg,hPos,h4,hden⟩:=hS hξ hist j t g₁ g₂ ζ h0 h1
  let : IsProbabilityMeasure ν:=hν
  refine ⟨hν,hM,f,hf,hReg,hPos,h4,hden,?_⟩
  intro η i hη h p₁ hh₀ hh₁ hp hw q φ hφ K' hK'
  exact VisitTerminalWeakMarks.actual ν hM f hf hReg hPos h4 η i hη hh₀ hh₁ hp hw q (fun y=>inner ℝ q (F.force (Real.sqrt (3/4)) y))
    ((force2 F ν hM q).integrable (by norm_num)) φ hφ K' hK'
end
end ColdStartV13.VisitTerminalTrueWeak
#print axioms ColdStartV13.VisitTerminalTrueWeak.actual
namespace ColdStartV13.VisitTerminalOriginalMarks
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalOriginalRead
open ColdStartV13.VisitTerminalNativeLikelihood ColdStartV13.VisitTerminalGaussianScore
open ColdStartV13.VisitTerminalSpatialMotion ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.ExponentialSquareMoment
open ColdStartV13.VisitTerminalNativeMarks ColdStartV13.VisitTerminalNativePacking
noncomputable section
set_option maxHeartbeats 700000
abbrev Z (m d:ℕ) := State d (m+1)
def dirB {m d:ℕ} (r:C m) (q:Space d) : B m d := (0,(innerSL ℝ r).smulRight q)
theorem bx_eq {m d:ℕ} (a:B m d) : (bc m d).symm a=bx a := by
  apply (bc m d).injective
  rw [(bc m d).apply_symm_apply]
  exact (br a).symm
theorem gco {m d:ℕ} (r:C m) (q:Space d) :
    ((bc m d).symm (dirB r q)).2=(r none) • q := by
  rw [bx_eq]
  change inner ℝ r (ax none) • q=(r none) • q
  rw [real_inner_comm,axread]
theorem drop {m d:ℕ} (x:Raw m d) (r:C m) :
    bank m d x r=(r none) • x.1.2+bank m d ((x.1.1,0),0) r := by
  have he (z:Raw m d) : bank m d z r=∑j:Option (Fin (m+1)),inner ℝ (ax j) r • col j z := by
    simp only [bank,sum_apply,ContinuousLinearMap.comp_apply]
    rfl
  rw [he,he,Fintype.sum_option,Fintype.sum_option]
  change inner ℝ (ax none) r • x.1.2+_=r none • x.1.2+(inner ℝ (ax none) r • (0:Space d)+_)
  rw [axread,smul_zero,zero_add]; rfl
/-- Gaussian-relative score evaluated on the full terminal tape is exactly a function
of the original (Y,A′,S) alone, on both the spare and transverse directions. -/
def raw {m d:ℕ} (f:Z m d→ℝ) (r:C m) (q:Space d) (z:Z m d) :=
  absScore f z (((bc m d).symm (dirB r q)).1)+inner ℝ q (bank m d ((z,0),0) r)
theorem source_raw {m d:ℕ} (f:Z m d→ℝ) (hf:ContDiff ℝ 2 f) (hp:∀z,0<f z)
    (x:Raw m d) (r:C m) (q:Space d) :
    source (oldDen f) (pack m d x) q r=raw f r q x.1.1 := by
  change fderiv ℝ (Real.log ∘ oldDen f) (old (pack m d x)) (dirB r q)+inner ℝ q (bank m d x r)=_
  rw [←same,split f hf hp,gco,drop x r,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm x.1.2 q]
  unfold raw;ring
/-- The tested spatial score also lives before either Gaussian augmentation. -/
def pos {m d:ℕ} (f:Z m d→ℝ) (q:Space d) (J:Space d→ℝ) (z:Z m d) :=
  absScore f z (((bc m d).symm (q,0)).1)+J z.1
theorem pos_raw {m d:ℕ} (f:Z m d→ℝ) (hf:ContDiff ℝ 2 f) (hp:∀z,0<f z)
    (x:Raw m d) (q:Space d) (J:Space d→ℝ) :
    fderiv ℝ (Real.log ∘ oldDen f) (old (pack m d x)) (q,0)+J (pack m d x).1=pos f q J x.1.1 := by
  rw [←same,split f hf hp,bx_eq]
  change absScore f x.1.1 _ - inner ℝ x.1.2 0 + _=_
  rw [inner_zero_right,sub_zero]
  unfold pos
  rw [bx_eq];rfl
end
end ColdStartV13.VisitTerminalOriginalMarks
#print axioms ColdStartV13.VisitTerminalOriginalMarks.source_raw
#print axioms ColdStartV13.VisitTerminalOriginalMarks.pos_raw
namespace ColdStartV13.VisitTerminalNativeProjected
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalOriginalRead
open ColdStartV13.VisitTerminalNativeLikelihood ColdStartV13.VisitTerminalGaussianScore
open ColdStartV13.VisitTerminalSpatialMotion ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.ExponentialSquareMoment
open ColdStartV13.VisitTerminalNativeMarks ColdStartV13.VisitTerminalNativePacking ColdStartV13.VisitTerminalOriginalMarks
open ColdStartV13.VisitTerminalFreeAxes ColdStartV13.VisitTerminalNativeRows
open ColdStartV13.VisitTerminalProjectedLaw ColdStartV13.VisitTerminalNoisyRow ColdStartV13.VisitTerminalReadGeometry
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical ColdStartV13.PolynomialMoment
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTerminalFixedHClock ColdStartV13.VisitTerminalRankLift
noncomputable section
set_option maxHeartbeats 850000
theorem bank_inflate {m d:ℕ} (x:Raw m d) : bank m d x=
    inflate (rows (fun i:Fin m=>peek i.castSucc x.1.1)) (sp m) (gs m) (peek (Fin.last m) x.1.1) x.1.2 := by
  apply ContinuousLinearMap.ext;intro v
  have he : bank m d x v=∑j:Option (Fin (m+1)),(v j) • col j x := by
    simp only [bank,sum_apply,ContinuousLinearMap.comp_apply]
    change (∑j:Option (Fin (m+1)),inner ℝ (ax j) v • col j x)=_
    simp only [axread]
  rw [he,Fintype.sum_option,Fin.sum_univ_castSucc,inflate_apply,evaluate]
  simp only [sp,gs,axread]
  change v none • x.1.2 + ((∑i:Fin m,v (some i.castSucc) • peek i.castSucc x.1.1)+v (some (Fin.last m)) • peek (Fin.last m) x.1.1)=_
  abel
theorem lin2 {A E:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    (μ:Measure A) (hM:HasMoment μ) (L:A→L[ℝ]E) : MemLp L 2 μ :=
  memLp_two_of_growth hM L.continuous.aestronglyMeasurable (C:=‖L‖) 1
    (ae_of_all _ (fun x=>(L.le_opNorm x).trans (mul_le_mul_of_nonneg_left (by simp) L.opNorm_nonneg)))
theorem score2 {m d:ℕ} (μ:Measure (Z m d)) [IsProbabilityMeasure μ] (f:Z m d→ℝ)
    (hf:ContDiff ℝ 2 f) (hp:∀x,0<f x) (h4:fourth μ f≠⊤) (u:Z m d) :
    MemLp (fun x=>absScore f x u) 2 μ := by
  have hD : Continuous (absScore f) := (hf.log (fun x=>(hp x).ne')).continuous_fderiv (by norm_num)
  have hh := (lintegral_ofReal_ne_top_iff_integrable (hD.norm.pow 4).aestronglyMeasurable
    (ae_of_all μ (fun x=>pow_nonneg (norm_nonneg (absScore f x)) 4))).1 h4
  have hu:Continuous (fun x=>absScore f x u) := (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp hD
  apply (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).2
  apply (((integrable_const (μ:=μ) (1:ℝ)).add hh).mul_const (‖u‖^2)).mono' (hu.norm.pow 2).aestronglyMeasurable
  exact ae_of_all _ (fun x=>by
    change ‖‖absScore f x u‖^2‖≤(1+‖absScore f x‖^4)*‖u‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hh' := pow_le_pow_left₀ (norm_nonneg _) ((absScore f x).le_opNorm u) 2
    rw [mul_pow] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (‖absScore f x‖^2-1),sq_nonneg (‖absScore f x‖^2)])
      (sq_nonneg _)))
def oldRead {m d:ℕ} (r:C m) (q:Space d) : Z m d→L[ℝ]ℝ :=
  (innerSL ℝ q).comp (((ContinuousLinearMap.apply ℝ (Space d) r).comp (bank m d)).comp
    (((ContinuousLinearMap.id ℝ (Z m d)).prod (0:Z m d→L[ℝ]Space d)).prod (0:Z m d→L[ℝ]Space d)))
theorem raw2 {m d:ℕ} (μ:Measure (Z m d)) [IsProbabilityMeasure μ] (hM:HasMoment μ) (f:Z m d→ℝ)
    (hf:ContDiff ℝ 2 f) (hp:∀x,0<f x) (h4:fourth μ f≠⊤) (r:C m) (q:Space d) :
    MemLp (raw f r q) 2 μ := (score2 μ f hf hp h4 _).add (lin2 μ hM (oldRead r q))
theorem raw_cont {m d:ℕ} (f:Z m d→ℝ) (hf:ContDiff ℝ 2 f) (hp:∀x,0<f x) (r:C m) (q:Space d) :
    Continuous (raw f r q) :=
  (((ContinuousLinearMap.apply ℝ ℝ ((bc m d).symm (dirB r q)).1).continuous.comp
    ((hf.log (fun z=>(hp z).ne')).continuous_fderiv (by norm_num))).add (oldRead r q).continuous)
theorem project {m d:ℕ} (μ:Measure (Z m d)) [IsProbabilityMeasure μ] (hM:HasMoment μ) (f:Z m d→ℝ)
    (hf:ContDiff ℝ 2 f) (hp:∀x,0<f x) (h4:fourth μ f≠⊤) (q:Space d) (k:C m)
    (η:Fin m→ℝ) (i:Fin m) (hη:∑j,(η j)^2≤1/128) {h p:ℝ} (hh:0≤h) (hh':h≤1/10) (hP:10≤p) (hW:h*(p+2)≤3/2) :
    let γ:=stdGaussian (Space d)
    let ν:=(μ.prod γ).prod γ
    let σ:=spareGain (spareCompletion η) (Fin.last m) (gain (p+2))
    let T:=(read (S:=Space d) (E:=Space d) (ncol η i) (path (ldir η) (act η) ((rho η)⁻¹^2) p h)).comp (pack m d)
    cost ν T (fun x=>source (oldDen f) (pack m d x) q k) ≤ cost (μ.prod γ)
      (fun z:(Z m d)×Space d=>((z.1.1, fun j:Fin m=>peek j.castSucc z.1),σ • peek (Fin.last m) z.1+√(1-σ^2) • z.2))
      (fun z=>raw f k q z.1) := by
  intro γ ν σ T
  have H:=VisitTerminalNativeRows.actual μ (fun z:Z m d=>z.1) measurable_fst η i hη
    (fun z j=>peek j.castSucc z) (by apply Measurable.of_eval;intro j;exact (peek j.castSucc).continuous.measurable)
    (peek (Fin.last m)) (peek (Fin.last m)).continuous.measurable (raw f k q) (raw_cont f hf hp k q).measurable
    (raw2 μ hM f hf hp h4 k q) hh hh' hP hW
  dsimp only at H
  let shuffle:=fun v:Space d×(Space d×Space d)=>((v.1,v.2.1),v.2.2)
  have hT:=fun x:Raw m d=>bank_inflate x
  have he: (fun x:Raw m d=>shuffle (T x))=fun z=>
    ((z.1.1.1, inflate (rows (fun j:Fin m=>peek j.castSucc z.1.1)) (sp m) (gs m) (peek (Fin.last m) z.1.1) z.1.2 (ncol η i)),
    obs (inflate (rows (fun j:Fin m=>peek j.castSucc z.1.1)) (sp m) (gs m) (peek (Fin.last m) z.1.1) z.1.2) (ldir η) (act η) h p ((rho η)⁻¹^2) z.2) := by
    funext z; apply Prod.ext
    · refine Prod.ext ?_ ?_
      · rfl
      · change bank m d z (ncol η i)+(0:ℝ) • z.2=_;rw [zero_smul,add_zero,hT]
    · change bank m d z (gain p • (act η+h • (act η-ldir η)))+noiseSD ((rho η)⁻¹^2) h p • z.2=_
      rw [hT,map_smul];simp only [obs,noiseSD,smul_add,smul_smul]
  rw [←he] at H
  have hsh: (inferInstance:MeasurableSpace ((Space d×Space d)×Space d)).comap (shuffle ∘ T)=
    (inferInstance:MeasurableSpace (Space d×(Space d×Space d))).comap T := by
    let g:= (MeasurableEquiv.prodAssoc (α:=Space d) (β:=Space d) (γ:=Space d)).symm
    change (inferInstance:MeasurableSpace ((Space d×Space d)×Space d)).comap (g ∘ T)=_
    rw [←MeasurableSpace.comap_comp,g.measurableEmbedding.comap_eq]
  have hm: (fun x:Raw m d=>source (oldDen f) (pack m d x) q k)=fun x=>raw f k q x.1.1 :=funext fun x=>source_raw f hf hp x k q
  unfold cost at H ⊢
  rw [show (fun x:Raw m d=>shuffle (T x))=shuffle ∘ T from rfl,hsh] at H
  rw [hm];exact H
end
end ColdStartV13.VisitTerminalNativeProjected
#print axioms ColdStartV13.VisitTerminalNativeProjected.project
