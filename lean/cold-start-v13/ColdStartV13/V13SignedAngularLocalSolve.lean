import ColdStartV13.V13SignedAngularChart

open Filter Function Set
open scoped Topology ContDiff

namespace ColdStartV13.SignedAngularChart
noncomputable section

variable {Ω E : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [CompleteSpace E]

local notation "Path" => C(Ω,E)
local notation "KOp" => Path →L[ℝ] Path

omit [CompactSpace Ω] in
private theorem radicand_pos {t θ : ℝ} (hdisk : t^2+θ^2<1)
    (h v : C(Ω,ℝ)) (hh : ∀ u, |h u| ≤ 1) (hv : ∀ u, |v u| ≤ 1) (u : Ω) :
    0 < radicand t θ h v u := by
  have hh₂ : (h u)^2 ≤ 1 := by nlinarith [(abs_le.mp (hh u)).1,(abs_le.mp (hh u)).2]
  have hv₂ : (v u)^2 ≤ 1 := by nlinarith [(abs_le.mp (hv u)).1,(abs_le.mp (hv u)).2]
  simp only [radicand,ContinuousMap.sub_apply,ContinuousMap.one_apply,
      ContinuousMap.pow_apply,ContinuousMap.smul_apply,smul_eq_mul,mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left hh₂ (sq_nonneg t),
    mul_le_mul_of_nonneg_left hv₂ (sq_nonneg θ)]

set_option maxHeartbeats 700000 in
/-- Construct the varying-width signed two-leg force path and its exact
local center, with the prescribed operator norm/force Lipschitz budget.
The result includes agreement with every actual solution in the disk. -/
theorem signed_center_exists_contDiffAt
    (n : ℕ) (hn : n ≠ 0)
    (G : ℝ×E→E) (hG : ContDiffOn ℝ n G (Ioi 0 ×ˢ univ))
    {r t ψ z₀ : ℝ} (hr : 0<r) (hdisk : t^2 + (signedAngle ψ z₀)^2 < 1)
    (h v : C(Ω,ℝ)) (hh : ∀ u, |h u| ≤ 1) (hv : ∀ u, |v u| ≤ 1)
    (H V : KOp) (d₀ d₁ : Path) {a L : NNReal}
    (hLip : ∀ s, 0<s → s≤r → LipschitzWith a (fun y => G (s,y)))
    (hBound : ∀ z, t^2 + (signedAngle ψ z)^2 < 1 →
      ‖H + (signedAngle ψ z)^2 • V‖₊ ≤ L) (hsmall : L*a<1) :
    ∃ (Y : ℝ → Path) (Q : ℝ × Path → Path),
      ContDiffAt ℝ n Y z₀ ∧ ContDiffAt ℝ n (fun z => Q (z,Y z)) z₀ ∧
      ∀ z, t^2 + (signedAngle ψ z)^2 < 1 →
        (∀ y u, Q (z,y) u =
          G (r * Real.sqrt (radicand t (signedAngle ψ z) h v u), y u)) ∧
        (∀ y, y = d₀ + signedAngle ψ z • d₁ +
          (H + (signedAngle ψ z)^2 • V) (Q (z,y)) ↔ y = Y z) := by
  let I : Set ℝ := {z | t^2 + (signedAngle ψ z)^2 < 1}
  let pfun := fun (z : ℝ) (y : Path) (u : Ω) =>
    (r * Real.sqrt (radicand t (signedAngle ψ z) h v u),y u)
  have hP (z : ℝ) (hz : z ∈ I) (y : Path) :
      ∀ u, pfun z y u ∈ Ioi (0:ℝ) ×ˢ (univ : Set E) :=
    fun u => ⟨mul_pos hr (Real.sqrt_pos.mpr (radicand_pos hz h v hh hv u)),mem_univ _⟩
  have hCont (z : ℝ) (hz : z ∈ I) (y : Path) : Continuous (fun u => G (pfun z y u)) := by
    have hp : Continuous (pfun z y) :=
      (continuous_const.mul (radicand t (signedAngle ψ z) h v).continuous.sqrt).prodMk y.continuous
    rw [← continuousOn_univ]
    exact hG.continuousOn.comp hp.continuousOn (fun u _ => hP z hz y u)
  let Q : ℝ × Path → Path := fun p => if hz : p.1 ∈ I then
    ⟨fun u => G (pfun p.1 p.2 u), hCont p.1 hz p.2⟩ else 0
  have hQ (z : ℝ) (hz : z ∈ I) (y : Path) (u : Ω) : Q (z,y) u = G (pfun z y u) := by
    simp only [Q,dite_eq_left hz,ContinuousMap.coe_mk]
  have hQLip (z : ℝ) (hz : z ∈ I) : LipschitzWith a (fun y => Q (z,y)) := by
    refine LipschitzWith.of_dist_le_mul (fun y w => ?_)
    rw [dist_eq_norm,dist_eq_norm]
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro u
    simp only [ContinuousMap.sub_apply]
    rw [hQ z hz,hQ z hz]
    have harg : radicand t (signedAngle ψ z) h v u ≤ 1 := by
      simp only [radicand,ContinuousMap.sub_apply,ContinuousMap.one_apply,
        ContinuousMap.pow_apply,ContinuousMap.smul_apply]
      nlinarith [sq_nonneg (t • h u),sq_nonneg (signedAngle ψ z • v u)]
    have hw : (pfun z y u).1 ≤ r :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr harg) hr.le).trans_eq (mul_one r)
    exact ((hLip (pfun z y u).1 (hP z hz y u).1 hw).norm_sub_le (y u) (w u)).trans
      (mul_le_mul_of_nonneg_left ((y-w).norm_coe_le_norm u) a.coe_nonneg)
  let A : ℝ → KOp := fun z => H + (signedAngle ψ z)^2 • V
  let D : ℝ → Path := fun z => d₀ + signedAngle ψ z • d₁
  let B : ℝ → Path → Path := fun z y => D z + A z (Q (z,y))
  have hC (z : ℝ) (hz : z ∈ I) : ContractingWith (L*a) (B z) := by
    refine ⟨hsmall, LipschitzWith.of_dist_le_mul fun y w => ?_⟩
    have hA : LipschitzWith L (A z) := (A z).lipschitzWith.weaken (hBound z hz)
    dsimp [B]
    rw [dist_add_left]
    exact (hA.comp (hQLip z hz)).dist_le_mul y w
  let Y : ℝ → Path := fun z => if hz : z ∈ I then ContractingWith.fixedPoint _ (hC z hz) else 0
  have hY (z : ℝ) (hz : z ∈ I) : Y z = B z (Y z) := by
    simp only [Y,dite_eq_left hz]
    exact (hC z hz).fixedPoint_isFixedPt.eq.symm
  have hI : ∀ᶠ z in 𝓝 z₀, z ∈ I := by
    have hcont : Continuous (fun z => t^2+(signedAngle ψ z)^2) := by unfold signedAngle; fun_prop
    exact hcont.continuousAt.eventually_lt continuousAt_const hdisk
  obtain ⟨hsY,hsQ⟩ := signed_center_contDiffAt n hn G hG hr hdisk h v hh hv H V d₀ d₁ Y Q
    (hI.mono hQ) (k := fun _ => L*a) (hI.mono hC) (hI.mono hY)
  refine ⟨Y,Q,hsY,hsQ,fun z hz => ⟨hQ z hz,fun y => ?_⟩⟩
  change y = B z y ↔ y = Y z
  constructor
  · intro hy
    change y = (if hz : z ∈ I then ContractingWith.fixedPoint _ (hC z hz) else 0)
    rw [dite_eq_left (show z ∈ I from hz)]
    exact (hC z hz).fixedPoint_unique hy.symm
  · rintro rfl
    exact hY z hz

end
end ColdStartV13.SignedAngularChart

#print axioms ColdStartV13.SignedAngularChart.signed_center_exists_contDiffAt

