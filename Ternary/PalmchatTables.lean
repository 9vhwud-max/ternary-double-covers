import Ternary.PalmchatSupport

/-! Single-occurrence tests for a shared pair and different centres. -/
namespace Ternary.Palmchat
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
def commonA (A B C _T J : Nat) :=
  if A+B+C=0 ∨ A+B+C=2 ∨ (A+B+C=3 ∧ J=0) then 1 else 0

def fee (k b : Nat) := (1+b)*pointLine (k-b)

def billA (A B C T J U V Y : Nat) :=
  4*(J+C+U*commonA A B C T J+V*commonA A B J T C)+
  Y*fee (rank A B C T J) A+
  fee (rank A B C T J+(U+V+Y-1)) B

def leftJ (A B C _T _J : Nat) := if A+B+C≤1 then 1 else 0
def rightA (A B C T J : Nat) :=
  if (T=0 ∧ J=0) ∨ (A+B+C=3 ∧ T=0) then 1 else 0

def billJ (A B C T J U V : Nat) :=
  A+U*leftJ A B C T J+V*rightA C J T A B

set_option synthInstance.maxSize 8192 in
theorem tables :
    ∀ (A B C T J U V Y : Fin 2), valid A B C T J U V Y →
    (V.val*ban A B J T C=0 → billA A B C T J U V Y≤8) ∧
    (V.val*ban C J T A B=0 → billJ A B C T J U V≤1) := by
  unfold valid
  decide +kernel

theorem check_row (f : Frame L s u a b c t j) {x : Box 6} (p : x∈L)
    (o : u≠α) (n : v≠α) (r : u≠v) :
    (ht x s v*ban (bit x a) (bit x b) (bit x j) (bit x t) (bit x c)=0 →
      billA (bit x a) (bit x b) (bit x c) (bit x t) (bit x j)
        (ht x s u) (ht x s v) (ht x s α)≤8) ∧
    (ht x s v*ban (bit x c) (bit x j) (bit x t) (bit x a) (bit x b)=0 →
      billJ (bit x a) (bit x b) (bit x c) (bit x t) (bit x j)
        (ht x s u) (ht x s v)≤1) := by
  have := hits3 x s o n r
  have := Kestrel.bits x s
  have h (i : I) : bit x i<2 := by have := Kestrel.bits x i; omega
  have k (l : Letter) : ht x s l<2 := by have := hit_cases x s l; omega
  exact tables ⟨_,h a⟩ ⟨_,h b⟩ ⟨_,h c⟩ ⟨_,h t⟩ ⟨_,h j⟩
    ⟨_,k u⟩ ⟨_,k v⟩ ⟨_,k α⟩ ⟨by simp only; omega,by simp only; omega,accepts f p⟩

end Ternary.Palmchat
