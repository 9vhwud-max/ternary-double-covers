import Ternary.PipitParity

/-! All-pair skeletons force exactly balanced mask parities. Express the global extra cost as local nonnegative reserves. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K E H : Ax} {L A B : Fam} {M N : Cargo} {i : Nat} {x y t : W} {b : Crate}

theorem Fits.narrow (h : Fits I L M) (p : 0 < L.length) (hb : b ∈ M) :
    ¬ Broad I b := by
  intro broad
  have ex (i) : ∃ a, i ∈ I → b i = .omitOne a := by
    by_cases hi : i ∈ I
    · obtain ⟨a,f⟩ := broad _ hi;exact ⟨a,fun _ => f⟩
    · exact ⟨0,fun v => False.elim (hi v)⟩
  let y i := Classical.choose (ex i)
  have e : ∀ i ∈ I, b i = (pairBox y) i := fun i hi => Classical.choose_spec (ex i) hi
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos p
  obtain ⟨u,f,g⟩ := common I x y
  have congr {J : Ax} (q : ∀ i ∈ J, b i = (pairBox y) i) : lit J b u = lit J (pairBox y) u := by
    induction J with
    | nil => rfl
    | cons i J ih =>
      rw [lit,lit,q i List.mem_cons_self,ih (fun _ hj => q _ (List.mem_cons_of_mem _ hj))]
  have eq := congr e
  rw [lit_pair] at eq
  have := attended hb I u
  have := inside hx I u
  have := h u;omega

theorem Fits.all_prices (h : Fits I L M) (p : 0 < L.length) :
    2*total (parts I) (evens (prize I M)) = 2^I.length * M.length := by
  have e : evens (prize I M) = fun E => total M (fun b => evens (price I b) E) := by
    funext E
    by_cases c : E.length%2=0
    · simp only [evens,c,ite_true];rfl
    · simp [evens,c,total_const]
  rw [e,total_swap,←total_scale,←total_const]
  exact total_eq fun b hb => (prices I b).2 (h.narrow p hb)

def delta (I : Ax) (M : Cargo) (E : Ax) :=
  evens (prize I M) E - evens (allowance I) E

def bank (I : Ax) (M : Cargo) := total (parts I) (delta I M)

theorem delta_nil (h : Fits I L M) (d : I.Nodup) : delta I M [] = 0 := by
  have u := h.volume d
  simp [delta,evens,prize,allowance,bulk]
  have : total M (fun b => bulk I b) = total M (bulk I) := rfl
  omega

theorem Fits.account (h : Fits I L M) (d : I.Nodup) (p : 0 < L.length) :
    2^I.length * (L.length + M.length) =
    2^I.length * (2^I.length+1) + 2*bank I M := by
  have e : total (parts I) (evens (prize I M)) +
      total (parts I) (fun E => if E=[] then 3^I.length - total M (bulk I) else 0)
      = total (parts I) (evens (allowance I)) + bank I M := by
    unfold bank
    rw [←total_plus,←total_plus]
    apply total_eq
    intro E he
    by_cases c : E=[]
    · subst E
      have u := h.volume d
      have : total M (fun b => bulk I b) = total M (bulk I) := rfl
      simp [delta,evens,prize,allowance,bulk];omega
    have w := List.length_pos_iff.mpr c
    by_cases q : E.length%2=0
    · have u := funding h d (part_sub he) (by omega)
      simp [delta,evens,c,q,allowance];omega
    · simp [delta,evens,c,q]
  rw [parts_empty] at e
  have y := h.all_prices p
  have z := (baselines I).2
  have v := h.volume d
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,←Nat.mul_pow,
    show 2*2 = 4 by decide]
  omega

end Ternary.Pipit
