# The controls of Remember and Partition. Sourced by scripts/controls.sh,
# which has control. The test of the world state is run alone, so that a
# control is caught by it.
state_test=(go test -tags leanmodel -count=1 -run '^TestGoAgreesWithLeanState$' ./internal/leanmodel/)

control "state: Remember keeps no value it read" remember.go \
    's/\tr\.kept = append\(r\.kept, v\)\n/\t_ = v\n/' \
    "${state_test[@]}"
control "state: Remember reads the source again after its end" remember.go \
    's/\t\tr\.done = true\n\t\treturn zero, false/\t\tr.next = nil\n\t\treturn zero, false/' \
    "${state_test[@]}"
control "state: Partition reads the source again on each read" partition.go \
    's/s\.in, s\.out, s\.done = in, out, true/s.in, s.out, s.done = in, out, false/' \
    "${state_test[@]}"
control "state: Partition puts a matched value on the other side" partition.go \
    's/\t\t\tin = append\(in, e\)\n/\t\t\tout = append(out, e)\n/' \
    "${state_test[@]}"
