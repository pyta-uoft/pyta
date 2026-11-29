fruits = (name.upper() for name in ["apple", "banana"])

for basket in ["red basket", "blue basket"]:
    for fruit in fruits:  # Error on this line
        print(basket, fruit)
