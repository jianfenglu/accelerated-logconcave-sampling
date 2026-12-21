import ColdStartV13.VisitChargeBounds
import ColdStartV13.RunCost
import ColdStartV13.VisitTraversalSetup

/-!
# Counted physical and decoder traversals

The stated operations build the root table and variance cache, then consume
them on the same executions, including root selection, exact Fejér weights,
and final weighted accumulation. The conditioned root pair and Gaussian
source are still inputs to these traversals.
-/

namespace ColdStartV13.VisitChargedTraversal

open Finset VisitArithmetic VisitController VisitPackedScope VisitTraversalSetup
open VisitRoutingArithmetic VisitChargedController VisitChargeBounds VisitRuleArithmetic
open VisitDenseArithmetic VisitVectorArithmetic VisitGrid VisitScales Precision VisitTableArithmetic

noncomputable section

def rootReadRun {p d : ℕ} (block : PackedTable p d) (task : Task) (i : Clock p) :
    Exec (PackedConfig p d) :=
  (tableGetRun (.inl i) block).thenDo fun row =>
    Exec.pure ⟨row.getD ⟨0,1,1,[]⟩,[block],[.root i.val],task⟩

theorem rootReadRun_exact {p d : ℕ} (X Z : Vec d) (task : Task) (i : Clock p) :
    (rootReadRun (rootBlock X Z) task i).value = packedRoot task X Z i := by
  have hr := rootBlock_read (p:=p) X Z
  have hh : (tableGetRun (.inl i) (rootBlock X Z)).value = some (initialStored X Z i) := by
    change (rootBlock X Z).read (.inl i) = _
    rw [hr]
    rfl
  simp [rootReadRun, Exec.thenDo, Exec.pure, hh, packedRoot]

theorem rootReadRun_count {p d : ℕ} (block : PackedTable p d) (task : Task) (i : Clock p) :
    (rootReadRun block task i).tape.length ≤ 6*block.length := by
  simp only [rootReadRun, Exec.thenDo, Exec.pure, List.append_nil]
  exact tableGetRun_count _ _

private def rootIndexTest {p : ℕ} (i : Clock p) : Exec Bool :=
  (compareEq i.val 0).thenDo fun a =>
    (compareEq i.val ((2^p)^2)).thenDo fun b => ⟨!a && !b,[.compare]⟩

private theorem rootIndexTest_exact {p : ℕ} (i : Clock p) :
    (rootIndexTest i).value = decide (i.val ≠ 0 ∧ i.val ≠ (2^p)^2) := by
  by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = (2^p)^2 <;>
    simp [rootIndexTest, compareEq, Exec.thenDo, h0, h1]

def rootIndicesRun (p : ℕ) : Exec (List (Clock p)) :=
  let xs := List.finRange ((2^p)^2+1)
  let cs := mapRun rootIndexTest xs
  cs.thenDo fun checks =>
    Exec.pure (((xs.zip checks).filter Prod.snd).map Prod.fst)

private theorem checkedFilter {T : Type*} (xs : List T) (f : T → Bool) :
    (((xs.zip (xs.map f)).filter Prod.snd).map Prod.fst) = xs.filter f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h, ih]

theorem rootIndicesRun_exact (p : ℕ) : (rootIndicesRun p).value = rootIndices p := by
  simp only [rootIndicesRun, Exec.thenDo, Exec.pure, mapRun_exact, checkedFilter,
    rootIndexTest_exact, rootIndices]

theorem rootIndicesRun_count (p : ℕ) : (rootIndicesRun p).tape.length ≤ 3*((2^p)^2+1) := by
  simp only [rootIndicesRun, Exec.thenDo, Exec.pure, List.append_nil]
  have h := mapRun_cost_le (rootIndexTest (p:=p)) (List.finRange ((2^p)^2+1)) 3
    (fun i _ => by simp [rootIndexTest, compareEq, Exec.thenDo])
  simpa [Nat.mul_comm] using h

def rootCallRun {p d : ℕ} (q L : ℝ) (k : ℕ) (variance : ℕ → ℝ)
    (gradient : Vec d → Vec d) (noise : Noise p d) (block : PackedTable p d)
    (i : Clock p) : Exec (ℝ × Result d) :=
  (fejerRun (2*p) (gridN p) i).thenDo fun w =>
    (rootReadRun block .physical i).thenDo fun cfg =>
      (visitRun q L variance gradient noise k cfg).thenDo fun y =>
        Exec.pure (w,y)

theorem rootCallRun_exact {p d : ℕ} (hp : 1 ≤ p) (q L : ℝ) (k : ℕ) (variance : ℕ → ℝ)
    (hv : ∀ a < k, variance a = ForceTree.noiseVariance (outputWeight p) a)
    (gradient : Vec d → Vec d) (noise : Noise p d) (X Z : Vec d) (i : Clock p) :
    (rootCallRun q L k variance gradient noise (rootBlock X Z) i).value =
      (Quadrature.fejer (gridN p) i, visit q L gradient noise k (initialCfg .physical X Z i)) := by
  have ho : Quadrature.order (gridN p) = 2^(2*p) := by
    rw [order_gridN p hp, Nat.mul_comm 2 p, pow_mul]
  simp only [rootCallRun, Exec.thenDo, Exec.pure, rootReadRun_exact,
    fejerRun_exact ho]
  rw [visitRun_exact hp q L variance gradient noise k _ hv, packedRoot_abstract]

theorem rootCallRun_count {p d : ℕ} (q L : ℝ) (k : ℕ) (variance : ℕ → ℝ)
    (gradient : Vec d → Vec d) (noise : Noise p d) (block : PackedTable p d)
    (i : Clock p) (T : ℕ)
    (h : (visitRun q L variance gradient noise k (rootReadRun block .physical i).value).tape.length ≤ T) :
    (rootCallRun q L k variance gradient noise block i).tape.length ≤
      (6*p+gridN p*(6*gridN p*i.val+7)+i.val+8)+6*block.length+T := by
  have hw := fejerRun_cost_le (2*p) (gridN p) i
  have hr := rootReadRun_count block .physical i
  simp only [rootCallRun, Exec.thenDo, Exec.pure, List.append_nil, List.length_append]
  omega

def physicalTraverseRun {p d : ℕ} (q L : ℝ) (k : ℕ) (X Z : Vec d)
    (gradient : Vec d → Vec d) (noise : Noise p d) : Exec (Result d) :=
  (rootSetupRun p X Z).thenDo fun block =>
    (varianceRun p k).thenDo fun var =>
      (rootIndicesRun p).thenDo fun ix =>
        (mapRun (rootCallRun q L k (readCell var) gradient noise block) ix).thenDo fun children =>
          (accumulateRun children).thenDo fun y =>
            Exec.pure ⟨y,none,.descend (children.map fun c => c.2.trace)⟩

def decodeTraverseRun {p d : ℕ} (q L : ℝ) (k : ℕ) (X Z : Vec d)
    (gradient : Vec d → Vec d) (noise : Noise p d) : Exec (Result d) :=
  (rootSetupRun p X Z).thenDo fun block =>
    (varianceRun p k).thenDo fun var =>
      (rootReadRun block .decode (firstRoot p)).thenDo fun cfg =>
        visitRun q L (readCell var) gradient noise k cfg

theorem physicalTraverseRun_exact {p d : ℕ} (hp : 1 ≤ p) (q L : ℝ) (k : ℕ) (X Z : Vec d)
    (gradient : Vec d → Vec d) (noise : Noise p d) :
    (physicalTraverseRun q L k X Z gradient noise).value = physicalTraverse q L k X Z gradient noise := by
  have hv a (ha : a < k) := varianceRun_exact hp ha
  simp only [physicalTraverseRun, Exec.thenDo, Exec.pure, rootSetupRun_exact p hp,
    rootIndicesRun_exact, mapRun_exact, accumulateRun_exact, physicalTraverse]
  simp only [rootCallRun_exact hp q L k _ hv gradient noise X Z]

theorem decodeTraverseRun_exact {p d : ℕ} (hp : 1 ≤ p) (q L : ℝ) (k : ℕ) (X Z : Vec d)
    (gradient : Vec d → Vec d) (noise : Noise p d) :
    (decodeTraverseRun q L k X Z gradient noise).value = decodeTraverse q L k X Z gradient noise := by
  have hv a (ha : a < k) := varianceRun_exact hp ha
  simp only [decodeTraverseRun, Exec.thenDo, rootSetupRun_exact p hp, rootReadRun_exact, decodeTraverse]
  rw [visitRun_exact hp q L (readCell (varianceRun p k).value) gradient noise k _ hv, packedRoot_abstract]

private theorem sizeAux {p : ℕ} (hp : 4 ≤ p) :
    let M := (2^p:ℕ)
    let m := M^4
    4096 ≤ m ∧ M^2 ≤ m ∧ p ≤ m ∧ gridN p ≤ m ∧ M^2+1 ≤ 2*m := by
  dsimp only
  have hM : 16 ≤ (2^p:ℕ) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have hBig : 4096 ≤ ((2^p)^4:ℕ) :=
    (show 4096 ≤ 16^4 by decide).trans (Nat.pow_le_pow_left hM 4)
  have h1 : (2^p)^2 ≤ ((2^p)^4:ℕ) :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have h2 : p ≤ (2^p:ℕ) := by
    clear hp hBig h1 hM
    induction p with
    | zero => simp
    | succ b ih =>
      have hu : 0 < (2^b:ℕ) := by positivity
      rw [pow_succ]
      omega
  have h3 : p ≤ ((2^p)^4:ℕ) := h2.trans (Nat.le_self_pow (by decide) _)
  have h4 : gridN p ≤ ((2^p)^4:ℕ) :=
    (Nat.sub_le ..).trans ((Nat.div_le_self ..).trans h1)
  exact ⟨hBig,h1,h3,h4,by omega⟩

/-- An explicit polynomial bound that includes the endpoint additions to the rule. -/
private theorem ruleAux {p i : ℕ} (hp : 4 ≤ p) (hi : i ≤ (2^p)^2) :
    6*p+gridN p*(6*gridN p*i+7)+i+11 ≤ 32*(((2^p)^4:ℕ)^3) := by
  let m := (((2^p)^4):ℕ)
  obtain ⟨hm,hm2,hp',hg, _⟩ := sizeAux hp
  have hi' : i ≤ m := hi.trans hm2
  have hm1 : 1 ≤ m := by omega
  have hm12 : m ≤ m^2 := Nat.le_self_pow (by decide) _
  have hm23 : m^2 ≤ m^3 := Nat.pow_le_pow_right hm1 (by decide)
  have ha : 6*gridN p*i ≤ 6*m^2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 6 hg) hi').trans_eq (by ring)
  have hb : 6*gridN p*i+7 ≤ 13*m^2 := by omega
  have hc : gridN p*(6*gridN p*i+7) ≤ 13*m^3 :=
    (Nat.mul_le_mul hg hb).trans_eq (by ring)
  change _ ≤ 32*m^3
  have hp'' : p ≤ m := hp'
  omega

private theorem setupAux {d n M p H : ℕ} (hd : 1 ≤ d) (hN : 4096 ≤ n) (hM : M^2 ≤ n)
    (hp : p ≤ n) (hH : H ≤ n) :
    (n^4 + (M^2+1)*(6*p+3*M^2+6+2*d)) +
      ((M^2+1)*(32*n^3)+2*H^2) +
      3*(M^2+1) + (M^2+1)*(32*n^3+6*(M^2+1)) + 2*d*(M^2+1) ≤ d*n^8 := by
  let c := M^2+1
  have hn : 1 ≤ n := by omega
  have hn2 : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have hn3 : n^2 ≤ n^3 := Nat.pow_le_pow_right hn (by decide)
  have hn4 : n^3 ≤ n^4 := Nat.pow_le_pow_right hn (by decide)
  have hcap : c ≤ 2*n := by unfold c; omega
  have hR : 6*p+3*M^2+6+2*d ≤ 17*d*n := by
    have h1 := Nat.le_mul_of_pos_left n hd
    have h2 := Nat.le_mul_of_pos_right d hn
    have h3 : 1 ≤ d*n := hn.trans h1
    rw [Nat.mul_assoc]
    omega
  have ha : c*(6*p+3*M^2+6+2*d) ≤ 34*d*n^2 :=
    (Nat.mul_le_mul hcap hR).trans_eq (by ring)
  rw [Nat.mul_assoc] at ha
  have hb : c*(32*n^3) ≤ 64*n^4 :=
    (Nat.mul_le_mul_right _ hcap).trans_eq (by ring)
  have hc : 2*H^2 ≤ 2*n^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH _)
  have hF : 32*n^3+6*c ≤ 44*n^3 := by omega
  have he : c*(32*n^3+6*c) ≤ 88*n^4 :=
    (Nat.mul_le_mul hcap hF).trans_eq (by ring)
  have hh : 2*d*c ≤ 4*d*n :=
    (Nat.mul_le_mul_left _ hcap).trans_eq (by ring)
  rw [show 4*d*n = 4*(d*n) by ring] at hh
  have hbase : 1 ≤ n^4 := Nat.one_le_pow _ _ hn
  have hz : n^4 ≤ d*n^4 := Nat.le_mul_of_pos_left _ hd
  have hz2 : d*n^2 ≤ d*n^4 := Nat.mul_le_mul_left _ (hn3.trans hn4)
  have hz1 : d*n ≤ d*n^4 := Nat.mul_le_mul_left _ (hn2.trans (hn3.trans hn4))
  have hdn : d*n^4 ≤ d*n^7 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by decide))
  have hd8 : 256*(d*n^7) ≤ d*n^8 := calc
    _ = (d*n^7)*256 := Nat.mul_comm _ _
    _ ≤ (d*n^7)*n := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  change (n^4+c*(6*p+3*M^2+6+2*d))+(c*(32*n^3)+2*H^2)+
    3*c+c*(32*n^3+6*c)+2*d*c ≤ _
  omega

private theorem traversalBudget {A K s d : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s)
    (hcut : A^2 ≤ K) :
    d*n A K^8 + d*n A K^7 * VisitCost.fan (2^(s*A)) (K/2)^(K/2) ≤ d*n A K^K := by
  have ha : 1 ≤ A := by omega
  have hn : 2 ≤ n A K := by
    have hM : K ≤ M₀ A K := Nat.le_self_pow (by omega) _
    exact ((show 2 ≤ K by omega).trans hM).trans (Nat.le_self_pow (by decide) _)
  have hbig : 36 ≤ K := (show 36 ≤ A^2 by nlinarith).trans hcut
  have h4 := Nat.mod_eq_zero_of_dvd (four_dvd hK hdy)
  have hf : VisitCost.fan (2^(s*A)) (K/2)^(K/2) ≤ (n A K)^(3*(K/4)) := by
    rw [← M₀_dyadic hdy, M₀, n, M₀]
    exact VisitCost.fan_pow_le (by omega) h4 ha
  let m := n A K
  have h1 : d*m^8 ≤ d*m^(K-1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < m) (show 8 ≤ K-1 by omega))
  have h2 : 7+3*(K/4) ≤ K-1 := by omega
  calc
    _ ≤ d*m^8+d*m^7*m^(3*(K/4)) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hf) _
    _ = d*m^8+d*m^(7+3*(K/4)) := by ring
    _ ≤ d*m^(K-1)+d*m^(K-1) := Nat.add_le_add h1
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h2))
    _ ≤ d*m^(K-1)*m := by
      rw [← mul_two]
      exact Nat.mul_le_mul_left _ hn
    _ = _ := by rw [Nat.mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ K)]

private theorem depthAux {A K s : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) :
    4 ≤ s*A ∧ (n A K) = ((2^(s*A))^4:ℕ) ∧ K/2-1 ≤ n A K := by
  have hp : 4 ≤ s*A := (exponent_ge_four hK hdy).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hn : n A K = ((2^(s*A))^4:ℕ) := by
    change (M₀ A K)^4 = _
    rw [M₀_dyadic hdy]
  have hk : K ≤ n A K := (Nat.le_self_pow (by omega : A ≠ 0) K).trans (Nat.le_self_pow (by decide) _)
  exact ⟨hp,hn,(show K/2-1 ≤ K by omega).trans hk⟩

private theorem rootVisitCount {A K s d : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K)
    (hdy : K = 2^s) (hcut : A^2 ≤ K) (hd : 1 ≤ d) (hp : 1 ≤ s*A)
    (gradient : Vec d → Vec d) (noise : Noise (s*A) d) (X Z : Vec d) (task : Task) (i : Clock (s*A)) :
    (visitRun (q A K) (bits A K s) (readCell (varianceRun (s*A) (K/2-1)).value)
      gradient noise (K/2-1) (rootReadRun (rootSetupRun (s*A) X Z).value task i).value).tape.length ≤
      d*n A K^7 * VisitCost.fan (2^(s*A)) (K/2)^(K/2-1) := by
  rw [rootSetupRun_exact _ hp, rootReadRun_exact]
  apply visitRun_live_count hA hK hdy hcut hd _ gradient noise (K/2-1) 0
  · rw [packedRoot_abstract]
    exact .root task X Z i
  · exact packedRoot_sized _ _ _ _
  · omega
  · exact fun _ hi => varianceRun_exact hp hi

private theorem traversalSetupAux {p d k : ℕ} (hp : 4 ≤ p) (hd : 1 ≤ d)
    (hk : k ≤ ((2^p)^4:ℕ)) (X Z : Vec d) :
    let M := (2^p:ℕ)
    let m := M^4
    let c := M^2+1
    (rootSetupRun p X Z).tape.length + (varianceRun p k).tape.length +
      3*c+c*(32*m^3+6*c)+2*d*c ≤ d*m^8 := by
  dsimp only
  obtain ⟨hm,hm2,hp', _, _⟩ := sizeAux hp
  have hv := varianceRun_count_le p k
  have hv' := Nat.mul_le_mul_left (((2^p)^2:ℕ)+1) (ruleAux hp (le_refl ((2^p)^2)))
  have h := setupAux hd hm hm2 hp' hk
  exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (rootSetupRun_count_le p hp X Z)
      (hv.trans (Nat.add_le_add_right hv' _))) _) _) _).trans h

theorem physicalTraverseRun_count {A K s d : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K)
    (hdy : K = 2^s) (hcut : A^2 ≤ K) (hd : 1 ≤ d) (X Z : Vec d) (gradient : Vec d → Vec d)
    (noise : Noise (s*A) d) :
    (physicalTraverseRun (q A K) (bits A K s) (K/2-1) X Z gradient noise).tape.length ≤ d*n A K^K := by
  obtain ⟨hp,hn,hk⟩ := depthAux hA hK hdy
  have hp' : 1 ≤ s*A := by omega
  let p := s*A
  let k := K/2-1
  let M := (2^p:ℕ)
  let m := n A K
  let c := M^2+1
  let f := VisitCost.fan M (K/2)
  let W := 32*m^3
  let T := d*m^7*f^k
  let block : Exec (PackedTable p d) := rootSetupRun p X Z
  let var := varianceRun p k
  let ix := rootIndicesRun p
  let call := rootCallRun (q A K) (bits A K s) k (readCell var.value) gradient noise block.value
  let children := mapRun call ix.value
  have hroots : ix.value.length ≤ c := by
    rw [rootIndicesRun_exact]
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have hblock : block.value.length ≤ c := by
    rw [rootSetupRun_exact p hp']
    simp [rootBlock, c, M]
  have ht (i : Clock p) : (call i).tape.length ≤ W+6*c+T := by
    have hT := rootVisitCount hA hK hdy hcut hd hp' gradient noise X Z .physical i
    apply (rootCallRun_count _ _ _ _ _ _ _ _ T hT).trans
    have hR := ruleAux hp (Nat.le_of_lt_succ i.isLt)
    have hW : 6*p+gridN p*(6*gridN p*i.val+7)+i.val+8 ≤ W := by
      unfold W m
      rw [hn]
      change 6*p+gridN p*(6*gridN p*i.val+7)+i.val+8 ≤ 32*(((2^p)^4:ℕ)^3)
      exact (Nat.add_le_add_left (show 8 ≤ 11 by decide) _).trans hR
    exact Nat.add_le_add_right (Nat.add_le_add hW (Nat.mul_le_mul_left 6 hblock)) _
  have hc : children.tape.length ≤ c*(W+6*c+T) :=
    (mapRun_cost_le call ix.value _ (fun i _ => ht i)).trans (Nat.mul_le_mul_right _ hroots)
  have hadd : (accumulateRun children.value).tape.length ≤ 2*d*c := by
    apply (accumulateRun_cost_le _).trans
    rw [show children.value = ix.value.map (fun i => (call i).value) from mapRun_exact _ _,
      List.length_map]
    exact Nat.mul_le_mul_left _ hroots
  have hi : ix.tape.length ≤ 3*c := rootIndicesRun_count p
  have hcF : c ≤ f := by
    unfold f c VisitCost.fan
    omega
  have hK' : k+1 = K/2 := Nat.sub_add_cancel (by omega)
  have hVisit : c*T ≤ d*m^7*f^(K/2) := calc
    _ ≤ f*T := Nat.mul_le_mul_right _ hcF
    _ = d*m^7*f^(k+1) := by unfold T; ring
    _ = _ := by rw [hK']
  have hpre : block.tape.length+var.tape.length+3*c+c*(W+6*c)+2*d*c ≤ d*m^8 := by
    unfold W m
    rw [hn]
    exact traversalSetupAux hp hd (hn ▸ hk) X Z
  simp only [physicalTraverseRun, Exec.thenDo, Exec.pure, List.append_nil, List.length_append]
  change block.tape.length+(var.tape.length+(ix.tape.length+
    (children.tape.length+(accumulateRun children.value).tape.length))) ≤ _
  apply (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add hi (Nat.add_le_add hc hadd)) _) _).trans
  calc
    _ = (block.tape.length+var.tape.length+3*c+c*(W+6*c)+2*d*c)+c*T := by ring
    _ ≤ d*m^8+d*m^7*f^(K/2) := Nat.add_le_add hpre hVisit
    _ ≤ _ := traversalBudget hA hK hdy hcut

theorem decodeTraverseRun_count {A K s d : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K)
    (hdy : K = 2^s) (hcut : A^2 ≤ K) (hd : 1 ≤ d) (X Z : Vec d) (gradient : Vec d → Vec d)
    (noise : Noise (s*A) d) :
    (decodeTraverseRun (q A K) (bits A K s) (K/2-1) X Z gradient noise).tape.length ≤ d*n A K^K := by
  obtain ⟨hp,hn,hk⟩ := depthAux hA hK hdy
  have hp' : 1 ≤ s*A := by omega
  let p := s*A
  let k := K/2-1
  let M := (2^p:ℕ)
  let m := n A K
  let c := M^2+1
  let f := VisitCost.fan M (K/2)
  let W := 32*m^3
  let block : Exec (PackedTable p d) := rootSetupRun p X Z
  let var := varianceRun p k
  have hblock : block.value.length ≤ c := by
    rw [rootSetupRun_exact p hp']
    simp [rootBlock, c, M]
  have hread : (rootReadRun block.value .decode (firstRoot p)).tape.length ≤ 6*c :=
    (rootReadRun_count _ _ _).trans (Nat.mul_le_mul_left _ hblock)
  have hpre : block.tape.length+var.tape.length+3*c+c*(W+6*c)+2*d*c ≤ d*m^8 := by
    unfold W m
    rw [hn]
    exact traversalSetupAux hp hd (hn ▸ hk) X Z
  have hc : 1 ≤ c := by unfold c; omega
  have h1 : 6*c ≤ c*(W+6*c) :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ hc)
  have hpre' : block.tape.length+var.tape.length+6*c ≤ d*m^8 := by omega
  have hf : 0 < f := by unfold f VisitCost.fan; omega
  have hdepth : k ≤ K/2 := by unfold k; omega
  have hVisit := (rootVisitCount hA hK hdy hcut hd hp' gradient noise X Z .decode
    (firstRoot p)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hf hdepth))
  simp only [decodeTraverseRun, Exec.thenDo, List.length_append]
  have hbudget := traversalBudget (d:=d) hA hK hdy hcut
  change block.tape.length+(var.tape.length+((rootReadRun block.value .decode
    (firstRoot p)).tape.length+_)) ≤ _
  have htot := (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add hread hVisit) var.tape.length) block.tape.length)
  exact htot.trans ((show block.tape.length+(var.tape.length+(6*c+d*m^7*f^(K/2))) ≤
    d*m^8+d*m^7*f^(K/2) from by rw [← add_assoc, ← add_assoc]; exact Nat.add_le_add_right hpre' _).trans hbudget)

def runChargedCost {A K s d : ℕ} (κ : ℝ) (gradient : Vec d → Vec d)
    (X Z : Fin (steps A K s κ+1) → Vec d)
    (noise : Fin (steps A K s κ+1) → Noise (s*A) d) : ℕ :=
  ∑ i, if i.val = steps A K s κ then
    (decodeTraverseRun (q A K) (bits A K s) (K/2-1) (X i) (Z i) gradient (noise i)).tape.length
    else (physicalTraverseRun (q A K) (bits A K s) (K/2-1) (X i) (Z i) gradient (noise i)).tape.length

theorem runChargedCost_bound {A K s d : ℕ} {u κ : ℝ} (hA : 90 ≤ A) (hK : 16 ≤ K)
    (hdy : K = 2^s) (hcut : A^2 ≤ K) (hd : 1 ≤ d) (hs : s = depthExponent A u)
    (hκ : 1 ≤ κ) (gradient : Vec d → Vec d) (X Z : Fin (steps A K s κ+1) → Vec d)
    (noise : Fin (steps A K s κ+1) → Noise (s*A) d) :
    (runChargedCost κ gradient X Z noise : ℝ) ≤ (d:ℝ)*allowance A u κ := by
  have hi (i : Fin (steps A K s κ+1)) :
      (if i.val = steps A K s κ then
        (decodeTraverseRun (q A K) (bits A K s) (K/2-1) (X i) (Z i) gradient (noise i)).tape.length
        else (physicalTraverseRun (q A K) (bits A K s) (K/2-1) (X i) (Z i) gradient (noise i)).tape.length) ≤
      d*n A K^K := by
    split
    · exact decodeTraverseRun_count hA hK hdy hcut hd _ _ _ _
    · exact physicalTraverseRun_count hA hK hdy hcut hd _ _ _ _
  have hn : runChargedCost κ gradient X Z noise ≤ (steps A K s κ+1)*(d*n A K^K) := by
    unfold runChargedCost
    convert (sum_le_card_nsmul univ _ _ (fun i _ => hi i)) using 1
    simp
  calc
    _ ≤ ((steps A K s κ+1:ℕ):ℝ) * ((d*n A K^K:ℕ):ℝ) := by exact_mod_cast hn
    _ = (d:ℝ)*(((steps A K s κ+1:ℕ):ℝ)*Q A K) := by rw [Nat.cast_mul, Q]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (allowance_bound hs hdy hK (by omega) hκ) (by positivity)


end
end ColdStartV13.VisitChargedTraversal
