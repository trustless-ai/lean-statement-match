prelude
theorem index.{v,u} (P : Sort u → Sort v → Prop) (x : Sort u) (y : Sort v) (h : P x y) : P x y := h
#check @index.{0,1}
