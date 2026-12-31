import Std

/- QArena pcover #16 by qarena_auto_research.
   https://qarena.ai/b/pcover/s/16 (CC BY 4.0)
   https://creativecommons.org/licenses/by/4.0/
   The first 50 columns of Christopher Smolen's 18 by 52 array,
   with symbols relabelled as X, Y, Z. -/
namespace Cover50
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

inductive Symbol where
  | X | Y | Z
deriving DecidableEq
open Symbol

def patterns : List (Symbol × Symbol) :=
  [(X,X),(X,Y),(X,Z),(Y,X),(Y,Y),(Y,Z),(Z,X),(Z,Y),(Z,Z)]

def covers {n : Nat} (L : List (Fin n → Symbol)) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∀ p ∈ patterns, ∃ r ∈ L, (r i, r j) = p

def setting (r : List Symbol) (i : Fin 50) : Symbol := r.getD i.val X

def witness : List (Fin 50 → Symbol) := [
  setting [X,X,X,X,X,Y,X,Y,Y,X,X,Y,X,Y,Y,Y,Y,Y,X,X,Y,X,Y,Y,Y,Y,Y,X,X,Y,X,Y,Y,Y,Y,Y,X,X,X,X,X,X,X,X,X,X,X,X,X,X],
  setting [X,X,Y,X,Y,X,Y,X,X,Y,Y,Y,Y,Y,X,Y,X,X,Y,Y,Y,Y,Y,X,Y,X,X,Y,Y,Y,Y,Y,X,Y,X,X,X,Y,Y,Y,Y,Y,Y,Y,Y,Y,Y,Y,Y,Y],
  setting [Y,Y,X,Y,X,X,X,X,X,Y,Y,X,Y,X,Y,X,Y,Y,Y,Y,X,Y,X,Y,X,Y,Y,Y,Y,X,Y,X,Y,X,Y,Y,X,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  setting [X,X,Z,X,Z,Z,Z,Z,Z,X,X,X,X,X,Z,X,Z,Z,Z,Z,Y,Z,Y,Z,Y,Z,Z,X,X,X,X,X,Z,X,Z,Z,X,X,X,X,Y,Y,Y,Y,Y,Y,Z,Z,Z,Z],
  setting [Z,Z,Z,Z,Z,X,Z,X,X,X,X,Z,X,Z,X,Z,X,X,Y,Y,Z,Y,Z,Z,Z,Z,Z,X,X,Z,X,Z,X,Z,X,X,X,Y,Y,Y,Z,Z,Z,Z,Z,Z,X,X,X,X],
  setting [Z,Z,X,Z,X,Z,X,Z,Z,Z,Z,X,Z,X,X,X,X,X,Z,Z,Z,Z,Z,Y,Z,Y,Y,Z,Z,X,Z,X,X,X,X,X,X,Z,Z,Z,X,X,X,X,X,X,Y,Y,Y,Y],
  setting [X,X,X,Y,X,X,Y,X,Y,X,X,X,Z,X,X,Z,X,Z,X,Z,X,X,Z,X,X,Z,X,Y,Z,Y,Z,Z,Y,Z,Z,Z,Y,X,Y,Z,X,X,Y,Y,Z,Z,X,X,Y,Y],
  setting [X,Y,X,X,Y,X,X,Y,X,X,Z,X,X,Z,X,X,Z,X,Z,X,Z,X,X,Z,X,X,X,Z,Z,Z,Y,Z,Z,Y,Z,Y,Y,Z,X,Y,Z,Z,X,X,Y,Y,Z,Z,X,X],
  setting [Y,X,Y,X,X,Y,X,X,X,Z,X,Z,X,X,Z,X,X,X,X,X,X,Z,X,X,Z,X,Z,Z,Y,Z,Z,Y,Z,Z,Y,Z,Y,Y,Z,X,Y,Y,Z,Z,X,X,Y,Y,Z,Z],
  setting [Y,Y,Y,Z,Y,Y,Z,Y,Z,Z,Z,Z,Y,Z,Z,Y,Z,Y,Y,Y,Y,X,Y,Y,X,Y,X,X,Z,X,X,Z,X,X,Z,X,Y,Z,X,Y,X,Y,Y,Z,X,Z,X,Y,Y,Z],
  setting [Y,Z,Y,Y,Z,Y,Y,Z,Y,Z,Y,Z,Z,Y,Z,Z,Y,Z,Y,X,Y,Y,X,Y,Y,X,Y,Z,X,Z,X,X,Z,X,X,X,Y,Y,Z,X,Z,X,X,Y,Z,Y,Z,X,X,Y],
  setting [Z,Y,Z,Y,Y,Z,Y,Y,Y,Y,Z,Y,Z,Z,Y,Z,Z,Z,X,Y,X,Y,Y,X,Y,Y,Y,X,X,X,Z,X,X,Z,X,Z,Y,X,Y,Z,Y,Z,Z,X,Y,X,Y,Z,Z,X],
  setting [X,Z,Z,Z,X,Z,Z,Z,X,Z,Y,Z,Z,Z,Y,Y,Z,Z,X,Z,X,X,X,Z,Z,X,X,X,Y,Y,Y,X,Y,Y,Y,X,Z,X,Z,Y,X,X,Z,Z,Y,Y,X,Z,Z,Y],
  setting [Z,X,Z,Z,Z,X,X,Z,Z,Z,Z,Y,Y,Z,Z,Z,Y,Z,X,X,Z,Z,X,X,X,Z,X,Y,X,Y,Y,Y,X,X,Y,Y,Z,Z,Y,X,Z,Z,Y,Y,X,X,Z,Y,Y,X],
  setting [Z,Z,X,X,Z,Z,Z,X,Z,Y,Z,Z,Z,Y,Z,Z,Z,Y,Z,X,X,X,Z,X,X,X,Z,Y,Y,X,X,Y,Y,Y,X,Y,Z,Y,X,Z,Y,Y,X,X,Z,Z,Y,X,X,Z],
  setting [Y,Z,Y,Y,Y,Z,Z,Y,Y,X,Y,Y,Y,X,Y,Y,Y,X,Y,Z,Z,Z,Y,Z,Z,Z,Y,Z,Y,Z,Z,Z,Y,Y,Z,Z,Z,X,Z,Y,Z,Y,Y,X,Z,X,Y,Y,X,X],
  setting [Y,Y,Z,Z,Y,Y,Y,Z,Y,Y,X,Y,Y,Y,X,X,Y,Y,Z,Y,Z,Z,Z,Y,Y,Z,Z,Z,Z,Y,Y,Z,Z,Z,Y,Z,Z,Z,Y,X,Y,X,X,Z,Y,Z,X,X,Z,Z],
  setting [Z,Y,Y,Y,Z,Y,Y,Y,Z,Y,Y,X,X,Y,Y,Y,X,Y,Z,Z,Y,Y,Z,Z,Z,Y,Z,Y,Z,Z,Z,Y,Z,Z,Z,Y,Z,Y,X,Z,X,Z,Z,Y,X,Y,Z,Z,Y,Y]]

-- Split the finite computation by first column to bound kernel memory.
private def rowOK (i : Fin 50) : Prop :=
  ∀ j : Fin 50, i ≠ j → ∀ p ∈ patterns, ∃ r ∈ witness, (r i, r j) = p

private theorem column0 : rowOK 0 := by unfold rowOK; decide +kernel
private theorem column1 : rowOK 1 := by unfold rowOK; decide +kernel
private theorem column2 : rowOK 2 := by unfold rowOK; decide +kernel
private theorem column3 : rowOK 3 := by unfold rowOK; decide +kernel
private theorem column4 : rowOK 4 := by unfold rowOK; decide +kernel
private theorem column5 : rowOK 5 := by unfold rowOK; decide +kernel
private theorem column6 : rowOK 6 := by unfold rowOK; decide +kernel
private theorem column7 : rowOK 7 := by unfold rowOK; decide +kernel
private theorem column8 : rowOK 8 := by unfold rowOK; decide +kernel
private theorem column9 : rowOK 9 := by unfold rowOK; decide +kernel
private theorem column10 : rowOK 10 := by unfold rowOK; decide +kernel
private theorem column11 : rowOK 11 := by unfold rowOK; decide +kernel
private theorem column12 : rowOK 12 := by unfold rowOK; decide +kernel
private theorem column13 : rowOK 13 := by unfold rowOK; decide +kernel
private theorem column14 : rowOK 14 := by unfold rowOK; decide +kernel
private theorem column15 : rowOK 15 := by unfold rowOK; decide +kernel
private theorem column16 : rowOK 16 := by unfold rowOK; decide +kernel
private theorem column17 : rowOK 17 := by unfold rowOK; decide +kernel
private theorem column18 : rowOK 18 := by unfold rowOK; decide +kernel
private theorem column19 : rowOK 19 := by unfold rowOK; decide +kernel
private theorem column20 : rowOK 20 := by unfold rowOK; decide +kernel
private theorem column21 : rowOK 21 := by unfold rowOK; decide +kernel
private theorem column22 : rowOK 22 := by unfold rowOK; decide +kernel
private theorem column23 : rowOK 23 := by unfold rowOK; decide +kernel
private theorem column24 : rowOK 24 := by unfold rowOK; decide +kernel
private theorem column25 : rowOK 25 := by unfold rowOK; decide +kernel
private theorem column26 : rowOK 26 := by unfold rowOK; decide +kernel
private theorem column27 : rowOK 27 := by unfold rowOK; decide +kernel
private theorem column28 : rowOK 28 := by unfold rowOK; decide +kernel
private theorem column29 : rowOK 29 := by unfold rowOK; decide +kernel
private theorem column30 : rowOK 30 := by unfold rowOK; decide +kernel
private theorem column31 : rowOK 31 := by unfold rowOK; decide +kernel
private theorem column32 : rowOK 32 := by unfold rowOK; decide +kernel
private theorem column33 : rowOK 33 := by unfold rowOK; decide +kernel
private theorem column34 : rowOK 34 := by unfold rowOK; decide +kernel
private theorem column35 : rowOK 35 := by unfold rowOK; decide +kernel
private theorem column36 : rowOK 36 := by unfold rowOK; decide +kernel
private theorem column37 : rowOK 37 := by unfold rowOK; decide +kernel
private theorem column38 : rowOK 38 := by unfold rowOK; decide +kernel
private theorem column39 : rowOK 39 := by unfold rowOK; decide +kernel
private theorem column40 : rowOK 40 := by unfold rowOK; decide +kernel
private theorem column41 : rowOK 41 := by unfold rowOK; decide +kernel
private theorem column42 : rowOK 42 := by unfold rowOK; decide +kernel
private theorem column43 : rowOK 43 := by unfold rowOK; decide +kernel
private theorem column44 : rowOK 44 := by unfold rowOK; decide +kernel
private theorem column45 : rowOK 45 := by unfold rowOK; decide +kernel
private theorem column46 : rowOK 46 := by unfold rowOK; decide +kernel
private theorem column47 : rowOK 47 := by unfold rowOK; decide +kernel
private theorem column48 : rowOK 48 := by unfold rowOK; decide +kernel
private theorem column49 : rowOK 49 := by unfold rowOK; decide +kernel

private theorem indices : ∀ i : Fin 50,
  i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 := by
  decide +kernel

theorem upper : covers witness ∧ witness.length = 18 := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  rcases indices i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact column0
  · exact column1
  · exact column2
  · exact column3
  · exact column4
  · exact column5
  · exact column6
  · exact column7
  · exact column8
  · exact column9
  · exact column10
  · exact column11
  · exact column12
  · exact column13
  · exact column14
  · exact column15
  · exact column16
  · exact column17
  · exact column18
  · exact column19
  · exact column20
  · exact column21
  · exact column22
  · exact column23
  · exact column24
  · exact column25
  · exact column26
  · exact column27
  · exact column28
  · exact column29
  · exact column30
  · exact column31
  · exact column32
  · exact column33
  · exact column34
  · exact column35
  · exact column36
  · exact column37
  · exact column38
  · exact column39
  · exact column40
  · exact column41
  · exact column42
  · exact column43
  · exact column44
  · exact column45
  · exact column46
  · exact column47
  · exact column48
  · exact column49

theorem pad {n : Nat} (L : List (Fin n → Symbol))
    (h : covers L) (short : L.length < 18) :
    ∃ T : List (Fin n → Symbol), covers T ∧ T.length = 17 := by
  let more := List.replicate (17 - L.length) (fun _ : Fin n => X)
  refine ⟨L ++ more, ?_, ?_⟩
  · intro i j ne p hp
    obtain ⟨r,hr,e⟩ := h i j ne p hp
    exact ⟨r,List.mem_append.mpr (Or.inl hr),e⟩
  · simp [more]; omega

theorem restrict50 {n : Nat} (lo : 50 ≤ n) (L : List (Fin n → Symbol)) (h : covers L) :
    ∃ T : List (Fin 50 → Symbol), covers T ∧ T.length = L.length := by
  let incl (i : Fin 50) : Fin n := ⟨i.val, by omega⟩
  let restrict (r : Fin n → Symbol) (i : Fin 50) := r (incl i)
  refine ⟨L.map restrict, ?_, by simp⟩
  intro i j ne p hp
  have diff : incl i ≠ incl j :=
    fun e => ne (Fin.ext (congrArg (fun x : Fin n => x.val) e))
  obtain ⟨r,hr,eq⟩ := h (incl i) (incl j) diff p hp
  exact ⟨restrict r,List.mem_map.mpr ⟨r,hr,rfl⟩,eq⟩

#print axioms upper
#print axioms pad
#print axioms restrict50
end Cover50
