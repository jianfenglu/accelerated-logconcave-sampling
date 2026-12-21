import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarZeroRootRead
import ColdStartV13.V0808TimeSampledLiteralRate
import ColdStartV13.VisitStackAuxiliaryFixedLengthDensity
import ColdStartV13.VisitStackAuxiliaryRetainKeep

/-! Forget the exact same unused rows on the compact gain array and
the padded time array. These ambient spaces are not identified. -/
namespace ColdStartV13.V0808GainStarPaddedRetained
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitMovingGainScore (readL)
open ColdStartV13.VisitRawFullDensity (fixed_ambient_density)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitJointPhaseDensityPullback (map_density_pullback)
open ColdStartV13.VisitSubarrayCoordinates (keep spareCompletion)
open ColdStartV13.VisitStackAuxiliaryRetainKeep (keep_std read_keep)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size slot not_spare)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select_root select_spare)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthDensity (raw_density)
open ColdStartV13.VisitCoefficientPhysicalPath (mass full)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.V0808UniformGainColumn (uniformRetained scaledReduction)
open ColdStartV13.V0808GainStarZeroRootRead (zeroScale actual_off)
open ColdStartV13.V0808GainNativeTangents (compactPath)
open ColdStartV13.V0808ClosedScheduledMean (b)
open ColdStartV13.V0808TimeSampledLiteralRate (coeff)
open ColdStartV13.VisitSparePhysical (precisionGain basis basis_adjoint scaledSpare spareGain)
open ColdStartV13.VisitNativeTraceRead (atom peek_atom)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.V0808ClosedNativeChart (slice root)
open ColdStartV13.V0808GainEndpointStarMaterial (StarMaterial)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitFullArrayChart (replaceRow)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitAmbientGainPDE (raw)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped BigOperators
noncomputable section
variable {d m n p h : ℕ}
local notation "X" => Space d
local notation "K" => (X×X)×X

def ports (r a : Fin m) (ha : r≠a) : Fin 2 ↪ Fin m :=
  ⟨Fin.cases r (fun _=>a),by
    intro i j hh
    fin_cases i <;> fin_cases j
    · rfl
    · exact (ha hh).elim
    · exact (ha hh.symm).elim
    · rfl⟩

def toTwo (i : Fin 2 ↪ Fin m) : State d m →L[ℝ] State d 2 :=
  (fst ℝ X (ArraySpace m d)).prod ((keep i).comp (snd ℝ X (ArraySpace m d)))

theorem raw_toTwo (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (i : Fin 2 ↪ Fin m) (c : Fin m→ℝ) (hc : ∀ j,j∉Finset.univ.map i→c j=0) :
    (densityLaw (vol d m) (raw k c)).map (toTwo i)=densityLaw (vol d 2) (raw k (c ∘ i)) := by
  let T := toTwo (d:=d) i
  let μ := (stdGaussian X).prod (stdGaussian (ArraySpace m d))
  let ν := (stdGaussian X).prod (stdGaussian (ArraySpace 2 d))
  let L := readL (d:=d) c
  let R := readL (d:=d) (c ∘ i)
  let q := k ∘ R
  have hL : k ∘ L=q ∘ T := by
    funext z
    change k (WithLp.toLp 2 (z.1,(lift c).adjoint z.2))=
      k (WithLp.toLp 2 (z.1,(lift (c ∘ i)).adjoint (keep i z.2)))
    rw [read_keep i c hc,comp_apply]
  have hγ : μ.map T=ν := by
    change ((stdGaussian X).prod (stdGaussian (ArraySpace m d))).map
      (Prod.map id (keep i))=ν
    rw [←Measure.map_prod_map _ _ measurable_id (keep i).continuous.measurable,Measure.map_id,keep_std]
  have hRaw : densityLaw μ (k ∘ L)=densityLaw (vol d m) (raw k c) :=
    (fixed_ambient_density _ (hk.comp L.contDiff) (fun z=>hkP (L z))).1
  have hRet : densityLaw ν q=densityLaw (vol d 2) (raw k (c ∘ i)) :=
    (fixed_ambient_density _ (hk.comp R.contDiff) (fun z=>hkP (R z))).1
  rw [←hRaw,hL,←hRet]
  change (μ.withDensity ((fun z=>ENNReal.ofReal (q z)) ∘ T)).map T=
    ν.withDensity (fun z=>ENNReal.ofReal (q z))
  rw [map_density_pullback μ T.continuous.measurable (hk.continuous.measurable.comp R.continuous.measurable).ennreal_ofReal,hγ]

theorem compact_coefficients (hg : 1≤p) (ζ : Reduction p (h+1)) {s q : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q) :
    let β := precisionGain q
    let a := slot (p:=p) (h:=h) none
    let z := Fin.last (physicalCount p h+size p h)
    let c := column (scaledReduction ζ zeroScale) s q
    c a=s/β ∧ c z=Real.sqrt (β^2-s^2)/β ∧ ∀i,i≠a→i≠z→c i=0 := by
  intro β a z c
  have h0 (i : Fin (Total p (h+1))) (hi : i≠0) : uniformRetained ζ s 0 i=0 := by
    revert hi
    refine Fin.cases ?_ (fun j _=>?_) i
    · exact fun h=>False.elim (h rfl)
    · simp only [uniformRetained,Fin.cases_succ,zero_mul]
  have hMass : mass (uniformRetained ζ s 0)=s^2 := by
    unfold mass
    rw [Finset.sum_eq_single (0:Fin (Total p (h+1)))]
    · rfl
    · intro i _ hi
      rw [h0 i hi]
      norm_num
    · simp
  have hc := (V0808GainNativeTangents.auxiliary hg ζ hs hq zeroScale).2.1
  refine ⟨?_,?_,V0808GainStarZeroRootRead.actual_off hg ζ hs hq⟩
  · dsimp only [c,a]
    rw [←hc,compactPath,select_root]
    let j : Fin (Total p (h+1)) := 0
    have hj : (0 : Fin (Total p (h+1)+1))=j.castSucc := Fin.ext rfl
    rw [hj,full,Fin.lastCases_castSucc]
    rfl
  · dsimp only [c,z]
    rw [←hc,compactPath,select_spare,full,Fin.lastCases_last]
    change Real.sqrt (β^2-mass (uniformRetained ζ s 0))/β=_
    rw [hMass]

theorem padded_coefficients (hn : 0<n) {s q : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) :
    let β := precisionGain q
    let a : Fin (n+1) := ⟨0,by omega⟩
    let z := Fin.last n
    let c := b (coeff n s) q
    c a=s/β ∧ c z=Real.sqrt (β^2-s^2)/β ∧ ∀i,i≠a→i≠z→c i=0 := by
  intro β a z c
  let e := spareCompletion (coeff n s)
  let j : Fin n := ⟨0,hn⟩
  have hJ : j.castSucc=a := Fin.ext rfl
  have hne : a≠z := by
    intro hh
    have h := congrArg Fin.val hh
    change 0=n at h
    omega
  have hMass : ∑ i,(coeff n s i)^2=s^2 := by
    rw [Finset.sum_eq_single j]
    · simp [coeff,j]
    · intro i _ hi
      have h : i.val≠0 := fun hh=>hi (Fin.ext hh)
      simp [coeff,h]
    · simp
  have hq : 0<1-s^2 := by nlinarith only [hs.1,hs.2,mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  have hz : e z=Real.sqrt (1-s^2) := by
    change Fin.snoc (α:=fun _ : Fin (n+1)=>ℝ) (coeff n s) (Real.sqrt (1-∑i,(coeff n s i)^2)) (Fin.last n)=_
    rw [Fin.snoc_last,hMass]
  have hzP : e z≠0 := by rw [hz]; exact (Real.sqrt_pos.mpr hq).ne'
  have hza : 1-(e z)^2=s^2 := by rw [hz,Real.sq_sqrt hq.le,sub_sub_cancel]
  refine ⟨?_,?_,?_⟩
  · change scaledSpare e z (spareGain e z β) a/β=s/β
    rw [scaledSpare,ite_eq_right hne,←hJ]
    change Fin.snoc (α:=fun _ : Fin (n+1)=>ℝ) (coeff n s) _ j.castSucc/β=_
    rw [Fin.snoc_castSucc]
    simp [coeff,j]
  · change scaledSpare e z (spareGain e z β) z/β=_
    rw [scaledSpare,ite_eq_left rfl,spareGain,hza,div_mul_cancel₀ _ hzP]
  · intro i hi hsp
    revert hi hsp
    refine Fin.lastCases ?_ (fun g ha hlast=>?_) i
    · exact fun _ hz=>False.elim (hz rfl)
    · change scaledSpare e z (spareGain e z β) g.castSucc/β=0
      rw [scaledSpare,ite_eq_right hlast]
      change Fin.snoc (α:=fun _ : Fin (n+1)=>ℝ) (coeff n s) _ g.castSucc/β=0
      rw [Fin.snoc_castSucc]
      have h0 : g.val≠0 := fun hg=>ha (Fin.ext hg)
      simp [coeff,h0]

theorem port_support (r a : Fin m) (ha : r≠a) (c : Fin m→ℝ)
    (hc : ∀i,i≠r→i≠a→c i=0) :
    ∀ j,j∉Finset.univ.map (ports r a ha)→c j=0 := by
  intro j hj
  have h₁ : r∈Finset.univ.map (ports r a ha) :=
    Finset.mem_map.mpr ⟨0,Finset.mem_univ _,rfl⟩
  have h₂ : a∈Finset.univ.map (ports r a ha) :=
    Finset.mem_map.mpr ⟨1,Finset.mem_univ _,rfl⟩
  exact hc j (fun h=>hj (h.symm ▸ h₁)) (fun h=>hj (h.symm ▸ h₂))

/-- Exact retained raw-law identity between the original compact
zero-reduction draw and the raw density used by the padded time mean. -/
theorem actual_raw (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (hg : 1≤p) (hn : 0<n) (ζ : Reduction p (h+1))
    {s q : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (hLaw : (momentumObservedLaw Λ (precisionGain q) (Real.sqrt (1-(precisionGain q)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    let a := slot (p:=p) (h:=h) none
    let z := Fin.last (physicalCount p h+size p h)
    let a' : Fin (n+1) := ⟨0,by omega⟩
    let z' := Fin.last n
    let ic := ports a z (not_spare none)
    let ip := ports a' z' (by intro hz; have hw := congrArg Fin.val hz; change 0=n at hw; omega)
    let Γ := observed Λ (scaledReduction ζ zeroScale) s q rfl (id : State d (M p h)→State d (M p h))
    let Γ' := densityLaw (vol d (n+1)) (raw k (b (coeff n s) q))
    Γ.map (toTwo ic)=Γ'.map (toTwo ip) := by
  intro a z a' z' ic ip Γ Γ'
  let ζ₀ := scaledReduction ζ zeroScale
  let c := column ζ₀ s q
  let c' := b (coeff n s) q
  have h₀ := raw_density Λ hg ζ₀ rfl hs hq k hk.continuous.measurable hLaw
  change Γ=densityLaw ((stdGaussian X).prod (stdGaussian (ArraySpace (M p h) d))) (k ∘ readL c) at h₀
  have hΓ : Γ=densityLaw (vol d (M p h)) (raw k c) :=
    h₀.trans (fixed_ambient_density _ (hk.comp (readL (d:=d) c).contDiff)
      (fun z=>hkP (readL c z))).1
  obtain ⟨hrc,hsc,hSupp⟩ := compact_coefficients hg ζ hs hq
  obtain ⟨hrp,hsp,hSupp'⟩ := padded_coefficients hn (q:=q) hs
  have hEq : c ∘ ic=c' ∘ ip := by
    funext j
    fin_cases j
    · exact hrc.trans hrp.symm
    · exact hsc.trans hsp.symm
  rw [hΓ,raw_toTwo k hk hkP ic c (port_support a z _ c hSupp)]
  change densityLaw (vol d 2) (raw k (c ∘ ic)) =
    (densityLaw (vol d (n+1)) (raw k c')).map (toTwo ip)
  rw [raw_toTwo k hk hkP ip c' (port_support a' z' _ c' hSupp'),hEq]

/-- The same proved two-row law survives any two fitted ambient maps
whose two-row action is the one literal chosen root action. -/
theorem transport (Γ : Measure (State d m)) (Γ' : Measure (State d n))
    (ic : Fin 2 ↪ Fin m) (ip : Fin 2 ↪ Fin n)
    (E : State d m→State d m) (E' : State d n→State d n) (H : State d 2→State d 2)
    (hE : Measurable E) (hE' : Measurable E') (hH : Measurable H)
    (hc : toTwo (d:=d) ic ∘ E=H ∘ toTwo ic)
    (hp : toTwo (d:=d) ip ∘ E'=H ∘ toTwo ip)
    (hEq : Γ.map (toTwo ic)=Γ'.map (toTwo ip)) :
    (Γ.map E).map (toTwo ic)=(Γ'.map E').map (toTwo ip) := by
  rw [Measure.map_map (toTwo ic).continuous.measurable hE,
    Measure.map_map (toTwo ip).continuous.measurable hE',hc,hp,
    ←Measure.map_map hH (toTwo ic).continuous.measurable,
    ←Measure.map_map hH (toTwo ip).continuous.measurable,hEq]


/-- Package the physical X, root momentum, and spare as the literal
three reads shared by the two ambient coordinate counts. -/
def tuple (r a : Fin m) : State d m →L[ℝ] K :=
  ((fst ℝ X (ArraySpace m d)).prod (peek r)).prod (peek a)

theorem toTuple_factor (r a : Fin m) (ha : r≠a) :
    (tuple (d:=d) 0 1 : State d 2→K) ∘ toTwo (ports r a ha)=tuple r a := by
  funext y
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · ext i
      rfl
  · ext i
    rfl

end
end ColdStartV13.V0808GainStarPaddedRetained
#assert_standard_axioms ColdStartV13.V0808GainStarPaddedRetained.actual_raw
#assert_standard_axioms ColdStartV13.V0808GainStarPaddedRetained.transport
#print axioms ColdStartV13.V0808GainStarPaddedRetained.actual_raw
