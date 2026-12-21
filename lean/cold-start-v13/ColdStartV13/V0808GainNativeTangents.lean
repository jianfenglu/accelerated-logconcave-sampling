import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808UniformGainColumn
import ColdStartV13.VisitStackAuxiliaryFixedLengthColumn

/-! Keep the actual coordinate embedding when converting the two
physical gain tangents into the compact normalized column. The
last coordinate stays last. The spare normalizer derivative is
obtained by differentiating the same reciprocal, not selected. -/
namespace ColdStartV13.V0808GainNativeTangents
open Set Finset
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total bare)
open ColdStartV13.VisitCoefficientPhysicalPath (mass retained full tangent retained_mass)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select select_spare)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.V0808UniformGainColumn (scaledReduction uniformRetained uniformDirection)
open scoped BigOperators
noncomputable section
variable {p h : ℕ}
local notation "I" => select (p:=p) (h:=h)
local notation "K" => Fin (M p h)
local notation "J" => Fin (Total p (h+1)+1)
local notation "sp" => Fin.last (physicalCount p h+size p h)

def db (q : ℝ) (v : J→ℝ) (i : K) : ℝ := v (I i)/precisionGain q

def compactPath (q : ℝ) (a : ℝ→Fin (Total p (h+1))→ℝ) (t : ℝ) (i : K) : ℝ :=
  full (precisionGain q) (a t) (I i)/precisionGain q

def normalization (q : ℝ) (a : ℝ→Fin (Total p (h+1))→ℝ) (t : ℝ) : ℝ :=
  (full (precisionGain q) (a t) (I sp))⁻¹

theorem restricted_mass (x : J→ℝ) : mass (x ∘ I)≤mass x := by
  calc
    mass (x ∘ I) = ∑ j ∈ univ.map I,(x j)^2 := by
      unfold mass
      rw [Finset.sum_map]
      rfl
    _≤mass x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _=>sq_nonneg (x j))

theorem native (hp : 1≤p) (ζ : Reduction p (h+1)) {s q t : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q)
    (a : ℝ→Fin (Total p (h+1))→ℝ)
    (ha : a t=retained p (h+1) ζ s) (v : J→ℝ)
    (hv : ∀ i,HasDerivAt (fun u=>full (precisionGain q) (a u) i) (v i) t) :
    let β := precisionGain q
    let c := column ζ s q
    let z := db q v
    let α := normalization q a t
    let dα := -(v (I sp))/(full β (a t) (I sp))^2
    compactPath q a t=c ∧
      (∀i,HasDerivAt (fun u=>compactPath q a u i) (z i) t) ∧
      HasDerivAt (normalization q a) dα t ∧
      α*c sp*β=1 ∧ dα*c sp+α*z sp=0 ∧
      mass (fun j=>β*z j)≤mass v := by
  intro β c z α dα
  have hβ : 0<β := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  have hβ₂ : (1:ℝ)/2≤β^2 := by
    change (1:ℝ)/2≤(Real.sqrt (q/(1+q)))^2
    rw [Real.sq_sqrt (by positivity : 0≤q/(1+q))]
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hA : mass (a t)≤1/128 := by
    rw [ha]
    refine (retained_mass hp ζ s).trans ?_
    nlinarith [sq_nonneg (1/16-s),mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  let b := full β (a t) (I sp)
  have hb : 0<b := by
    change 0<full β (a t) (select (p:=p) (h:=h) (Fin.last _))
    rw [select_spare,full,Fin.lastCases_last]
    exact Real.sqrt_pos.mpr (by linarith)
  have hE : ∀i,full β (a t) (I i)=β*c i := by
    rw [ha]
    exact congrFun (VisitStackAuxiliaryFixedLengthColumn.actual (d:=1) hp ζ hs hq).1
  have hComp : compactPath q a t=c := by
    funext i
    change full β (a t) (I i)/β=c i
    rw [hE,mul_div_cancel_left₀ _ hβ.ne']
  have hc : c sp=b/β := by rw [←hComp];rfl
  have hMul : (fun j=>β*z j)=v ∘ I := by
    funext j
    change β*(v (I j)/β)=v (I j)
    field_simp [hβ.ne']
  refine ⟨hComp,fun i=>(hv (I i)).div_const β,?_ ,?_ ,?_,?_⟩
  · exact (hv (I sp)).inv hb.ne'
  · change b⁻¹*c sp*β=1
    rw [hc]
    field_simp [hb.ne',hβ.ne']
  · change (-(v (I sp))/b^2)*c sp+b⁻¹*(v (I sp)/β)=0
    rw [hc]
    field_simp [hb.ne',hβ.ne']
    ; ring
  · rw [hMul]
    exact restricted_mass v

/-- The coefficient subtracted by the native pure read is the
derivative of the actual center's scalar column product. -/
theorem sigma_deriv (f : K→ℝ) (q t : ℝ)
    (a : ℝ→Fin (Total p (h+1))→ℝ) (v : J→ℝ)
    (hv : ∀ i,HasDerivAt (fun u=>full (precisionGain q) (a u) i) (v i) t) :
    HasDerivAt (fun u=>∑ i,f i*full (precisionGain q) (a u) (I i)) (∑ i,f i*v (I i)) t :=
  HasDerivAt.fun_sum (u:=univ) (fun i _=>(hv (I i)).const_mul (f i))

theorem physical (hp : 1≤p) (ζ : Reduction p (h+1)) {s q : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q) :
    let β := precisionGain q
    let a := retained p (h+1) ζ
    let v := tangent β (a s) (bare p (h+1) ζ)
    mass (fun j=>β*db q v j)≤4 ∧
      compactPath q a s=column ζ s q ∧
      ∀ i,HasDerivAt (fun u=>compactPath q a u i) (db q v i) s := by
  intro β a v
  have hβ₂ : (1:ℝ)/2≤β^2 := by
    change (1:ℝ)/2≤(Real.sqrt (q/(1+q)))^2
    rw [Real.sq_sqrt (by positivity : 0≤q/(1+q))]
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  obtain ⟨_,hm,hv⟩ := VisitCoefficientPhysicalPath.initial_path hp ζ hs hβ₂
  obtain ⟨hComp,hDer,_,_,_,hM⟩ := native hp ζ hs hq a rfl v hv
  exact ⟨hM.trans hm,hComp,hDer⟩

theorem auxiliary (hp : 1≤p) (ζ : Reduction p (h+1)) {s q : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q) (u : Icc (0:ℝ) 1) :
    let β := precisionGain q
    let a := uniformRetained ζ s
    let v := tangent β (a u) (uniformDirection ζ s)
    mass (fun j=>β*db q v j)≤2*s^2 ∧
      compactPath q a u=column (scaledReduction ζ u) s q ∧
      ∀ i,HasDerivAt (fun w=>compactPath q a w i) (db q v i) u := by
  intro β a v
  have hβ₂ : (1:ℝ)/2≤β^2 := by
    change (1:ℝ)/2≤(Real.sqrt (q/(1+q)))^2
    rw [Real.sq_sqrt (by positivity : 0≤q/(1+q))]
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  obtain ⟨hLit,_,hm,_,hv⟩ := V0808UniformGainColumn.actual hp ζ hs hβ₂ u
  obtain ⟨hComp,hDer,_,_,_,hM⟩ := native hp (scaledReduction ζ u) hs hq a hLit v hv
  exact ⟨hM.trans hm,hComp,hDer⟩

#print axioms physical
#assert_standard_axioms ColdStartV13.V0808GainNativeTangents.physical
#print axioms auxiliary
#assert_standard_axioms ColdStartV13.V0808GainNativeTangents.auxiliary
#print axioms sigma_deriv
#assert_standard_axioms ColdStartV13.V0808GainNativeTangents.sigma_deriv
#print axioms native
#assert_standard_axioms ColdStartV13.V0808GainNativeTangents.native
end
end ColdStartV13.V0808GainNativeTangents
